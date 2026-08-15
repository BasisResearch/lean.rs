import Lean
import Egrind.Db
import Egrind.Rules

/-!
# M5: grind-parity case splitting — candidate collection, selection, execution

grind's `Split.lean` drives its search with a *selected* case split: every internalized term
contributes candidates (`∨`/`∧`/`↔` props, `ite`/`dite` conditions, `match` applications,
`[grind cases]`-tagged inductives, inductive predicates), a heuristic picks the best ready one
(fewest cases, oldest generation), and a per-branch budget (`Config.splits`) bounds the tree
depth. egrind mirrors that shape at the tactic level, where grind's `GoalM` candidate state is
replaced by a rescan of the (small) goal/context each recursion step:

- **collection** (`collectSplitCandidates`) walks the hypotheses and every goal/hypothesis
  subterm, emitting candidates in discovery order — the stand-in for grind's generation;
- **selection** (`selectSplit?`) is grind's `isBetter` without generations: single-case
  non-recursive splits first, then fewer cases, then discovery order;
- **execution** happens in `egrindCore` (`Egrind.Tactic`): hypothesis splits via `cases`,
  condition splits via `Classical.em` + `cases`, `match` splits via grind's own **importable**
  `casesMatch` (the splitter application, discriminant equalities included);
- the **budget** follows grind's counter heuristic: the first branch of a non-recursive split
  is free (non-chronological exploration), every other branch decrements.

Soundness is untouched: every split is an ordinary `cases`/`Classical.em`/splitter application;
the branches must still be *closed* by the solvers/egg core, and those closures are
kernel-checked as before.
-/

open Lean Meta

namespace Egrind

/-- grind's `[grind cases]` database, read through the same public extension state as the
E-match DB (`Egrind.Db`): the `CasesTypes` map of tagged inductives (+ their `eager` flag). -/
def grindCasesTypes : MetaM Lean.Meta.Grind.CasesTypes :=
  return (Lean.Meta.Grind.grindExt.getState (← getEnv)).casesTypes

/-- How to perform a split. -/
inductive SplitKind where
  /-- `cases` on a hypothesis: `∨`, a `[grind cases]`-tagged inductive, or (under
  `+splitIndPred`) an inductive predicate. -/
  | hyp (fvarId : FVarId)
  /-- Assert `Classical.em c` and split the disjunction: `ite`/`dite` conditions (grind's
  `splitIte`) and propositional implication antecedents (grind's `splitImp`). -/
  | em (c : Expr)
  /-- Split a `match` application with grind's `casesMatch` splitter (importable): one branch
  per alternative, with `discr = pattern` equalities and overlap conditions as hypotheses. -/
  | matchApp (e : Expr)

/-- A collected split candidate. `idx` is discovery order — the tactic-level stand-in for
grind's generation in the selection heuristic. -/
structure SplitCandidate where
  kind     : SplitKind
  numCases : Nat
  isRec    : Bool := false
  idx      : Nat

/-- Is `c` already decided in the context — a hypothesis `c`, `¬c`, or `c ∨ ¬c`? (grind's
`checkIteCondStatus` resolution: a decided condition needs no split, and the branch that
asserted `Classical.em c` must not re-find it.) -/
def isDecidedCond (c : Expr) : MetaM Bool := do
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty == c then return true
    if ty.isAppOfArity ``Not 1 && ty.appArg! == c then return true
    if ty.isAppOfArity ``Or 2 && ty.appFn!.appArg! == c then return true
  return false

/-- The free variables the given expressions **project** — a `.proj` node or a projection-
function application whose structure argument is the variable. Used to gate structure-eta
splits (M9): destructuring is only worthwhile when a component is actually accessed. -/
partial def projectedFVars (es : Array Expr) : MetaM (Std.HashSet FVarId) := do
  let env ← getEnv
  let mut acc : Std.HashSet FVarId := {}
  for e in es do
    acc ← go env e acc
  return acc
where
  go (env : Environment) (e : Expr) (acc : Std.HashSet FVarId) :
      MetaM (Std.HashSet FVarId) := do
    match e with
    | .proj _ _ b =>
      let acc := if let .fvar fid := b then acc.insert fid else acc
      go env b acc
    | .app .. => do
      let mut acc := acc
      if let .const n _ := e.getAppFn then
        if let some info := env.getProjectionFnInfo? n then
          let args := e.getAppArgs
          if h : info.numParams < args.size then
            if let .fvar fid := args[info.numParams] then acc := acc.insert fid
      acc ← go env e.getAppFn acc
      for a in e.getAppArgs do
        acc ← go env a acc
      return acc
    | .mdata _ b => go env b acc
    | .lam _ t b _ | .forallE _ t b _ => go env b (← go env t acc)
    | .letE _ t v b _ => go env b (← go env v (← go env t acc))
    | _ => return acc

/-- Collect the goal's split candidates, in discovery order (hypotheses first — grind
internalizes them first — then goal/hypothesis subterms). `resolved` carries the terms already
split on along this branch (grind's `markCaseSplitAsResolved`), so a `match` split is not
re-selected in its own branches. -/
def collectSplitCandidates (goal : MVarId) (resolved : Array Expr)
    (splitIte : Bool := true) (splitImp : Bool := false) (splitIndPred : Bool := false)
    (casesExtra : NameSet := {}) :
    MetaM (Array SplitCandidate) := goal.withContext do
  let casesTypes ← grindCasesTypes
  let env ← getEnv
  let mut out : Array SplitCandidate := #[]
  let mut seenEm : Std.HashSet Expr := {}
  let mut seenMatch : Std.HashSet Expr := {}
  let mut idx := 0
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``Or 2 then
      out := out.push { kind := .hyp ldecl.fvarId, numCases := 2, idx }; idx := idx + 1
    else if ty.eq?.isSome then
      -- A **prop-equality** hypothesis `(A) = (B)` (the normalizer turns `A ↔ B` into this)
      -- decides by excluded middle on one side — grind splits internalized props' truth
      -- values; without this the negated-iff refutation shape never splits. Refutation mode
      -- only (goal `False`): ungated it charged every failing goal's split tree (+5
      -- timeouts at v74).
      if (← goal.getType).isConstOf ``False then
        if let some (_, a, _) := ty.eq? then
          if (← try Meta.isProp a catch _ => pure false) then
            unless (← isDecidedCond a) || seenEm.contains a do
              seenEm := seenEm.insert a
              out := out.push { kind := .em a, numCases := 2, idx }; idx := idx + 1
    else if let .const declName _ := ty.getAppFn then
      -- `[grind cases]`-tagged inductives; inductive predicates under `+splitIndPred`.
      -- The eager set (`And`/`Exists`/…) is destructured by the preamble, not split here.
      if declName != ``Or && !Lean.Meta.Grind.isBuiltinEagerCases declName then
        let tagged := casesTypes.isSplit declName || casesExtra.contains declName
        let indPred ← if !tagged && splitIndPred then
          pure (← isInductivePredicate? declName).isSome
        else pure false
        if tagged || indPred then
          if let some (.inductInfo info) := env.find? declName then
            -- Inversion refinement: count only the constructors a `cases` keeps — those whose
            -- conclusion's ctor-headed index positions agree with the hypothesis's. Selection
            -- then prefers the near-free *inversion* (`h₂ : HasType (.plus a b) t₂`, 1 viable
            -- case) over a generative split on a variable-indexed sibling — grind's order.
            let args := ty.getAppArgs
            let viable ← (do
              let mut viable := 0
              for ctor in info.ctors do
                let some (.ctorInfo ci) := env.find? ctor | viable := viable + 1
                let ok ← try
                  forallTelescopeReducing ci.type fun _ concl => do
                    let cargs := concl.getAppArgs
                    let mut ok := true
                    for a in args, ca in cargs do
                      if let .const an _ := a.getAppFn then
                        if let .const cn _ := ca.getAppFn then
                          let aCtor := (env.find? an).any fun i => i matches .ctorInfo _
                          let cCtor := (env.find? cn).any fun i => i matches .ctorInfo _
                          if aCtor && cCtor && an != cn then ok := false
                    pure ok
                catch _ => pure true
                if ok then viable := viable + 1
              pure viable)
            out := out.push
              { kind := .hyp ldecl.fvarId, numCases := viable, isRec := info.isRec, idx }
            idx := idx + 1
    -- grind's `splitImp`: an implication hypothesis `p → q` with a propositional antecedent
    -- splits on `Classical.em p` (the `p` branch then derives `q` by modus ponens).
    if splitImp then
      if let .forallE _ d b _ := ty then
        if !b.hasLooseBVar 0 && (← isProp ty) && (← isProp d) then
          unless (← isDecidedCond d) || seenEm.contains d do
            seenEm := seenEm.insert d
            out := out.push { kind := .em d, numCases := 2, idx }; idx := idx + 1
    -- `casesMatch` introduces overlap conditions such as
    -- `x = 0 → y = 0 → False`. Grind recognizes this shape with
    -- `isMatchCondCandidate` and propagates it specially. At tactic level, split the first
    -- equality premise; modus ponens exposes the next one on recursion. This is independent
    -- of the user-facing `splitImp` flag and remains bounded by the ordinary split budget.
    let matchCondTy ← whnfD ty
    let normalizedMatchCond :=
      match matchCondTy with
      | .forallE _ d b _ =>
        let firstEq := d.eq?.isSome || d.heq?.isSome
        let lastEq := b.not?.any fun e => e.eq?.isSome || e.heq?.isSome
        firstEq && lastEq
      | _ => false
    if Lean.Meta.Grind.isMatchCondCandidate matchCondTy || normalizedMatchCond then
      if let .forallE _ d _ _ := matchCondTy then
        if ← isProp d then
          unless (← isDecidedCond d) || seenEm.contains d do
            seenEm := seenEm.insert d
            out := out.push { kind := .em d, numCases := 2, idx }; idx := idx + 1
  -- Subterm candidates: `ite`/`dite` conditions and `match` applications.
  let mut space : Array Expr := #[← instantiateMVars (← goal.getType)]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    space := space.push (← instantiateMVars ldecl.type)
  -- Structure-eta splits (M9): a variable of a single-constructor, non-recursive, non-class
  -- structure that the goal/context *projects* destructures by `cases` (`x ↦ ⟨x.1, …⟩`;
  -- the normalization pass then reduces the projections). Single-case, so free under grind's
  -- budget rule.
  let projected ← projectedFVars space
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    unless projected.contains ldecl.fvarId do continue
    let ty ← instantiateMVars ldecl.type
    if let .const declName _ := ty.getAppFn then
      -- Fixed-width types stay eta-splittable HERE (late, after solvers/egg fail): goals the
      -- M12 bridge closes never reach this stage, and `Fin.count`-style structural goals
      -- still need the `⟨val, isLt⟩` exposure. Only the *eager* destructure is gated.
      if isStructure env declName && !Lean.isClass env declName then
        if let some (.inductInfo info) := env.find? declName then
          if info.ctors.length == 1 && !info.isRec then
            out := out.push { kind := .hyp ldecl.fvarId, numCases := 1, idx }
            idx := idx + 1
  for sub in collectSubterms space do
    if sub.hasLooseBVars then continue
    -- Applications are flattened, so a function-valued conditional may have arguments
    -- beyond `ite`/`dite`'s own five. Its condition is still argument one.
    let isIte := sub.getAppFn.isConstOf ``ite && sub.getAppNumArgs >= 5
    let isDIte := sub.getAppFn.isConstOf ``dite && sub.getAppNumArgs >= 5
    if isIte || isDIte then
      if splitIte then
        let c := sub.getAppArgs[1]!
        if !c.hasLooseBVars && !(← isDecidedCond c) && !seenEm.contains c then
          seenEm := seenEm.insert c
          out := out.push { kind := .em c, numCases := 2, idx }; idx := idx + 1
    else if let some info := isMatcherAppCore? env sub then
      unless seenMatch.contains sub || resolved.contains sub do
        seenMatch := seenMatch.insert sub
        out := out.push { kind := .matchApp sub, numCases := info.numAlts, idx }; idx := idx + 1
  return out

/-- grind's `isBetter` selection, with discovery order standing in for generation: a
single-case non-recursive split always wins; then fewer cases; then earlier discovery. -/
def selectSplit? (cands : Array SplitCandidate) : Option SplitCandidate :=
  cands.foldl (init := none) fun best? c =>
    match best? with
    | none => some c
    | some b =>
      let single  := c.numCases ≤ 1 && !c.isRec
      let bSingle := b.numCases ≤ 1 && !b.isRec
      let better :=
        if single != bSingle then single
        else if c.numCases != b.numCases then c.numCases < b.numCases
        else c.idx < b.idx
      if better then some c else best?

/-- The `match` congruence-equation theorems (grind's `addMatchEqns`) for every matcher
application among `known` terms: conditional equations `… → discrᵢ = patᵢ → … → match … = alt …`
whose premises a split branch's discriminant equalities discharge — exactly the conditional
shape egrind's Lean E-match loop (`Egrind.Saturate`) already handles, which is how a `match`
application reduces to the selected alternative after a `casesMatch` split. -/
def gatherMatchEqns (known : Array Expr) : MetaM (List Name) := do
  let env ← getEnv
  let mut out : List Name := []
  let mut seen : NameSet := {}
  for sub in known do
    if (isMatcherAppCore? env sub).isSome then
      if let .const mn _ := sub.getAppFn then
        unless seen.contains mn do
          seen := seen.insert mn
          try
            for eqn in ← Match.genMatchCongrEqns mn do
              out := eqn :: out
          catch _ => pure ()   -- no congruence equations (e.g. dependent motive): sound to skip
  return out

end Egrind
