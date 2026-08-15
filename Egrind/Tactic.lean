import Lean
import Sexp
import EggExpl
import Egrind.Reify
import Egrind.Reconstruct
import Egrind.Rules
import Egrind.Saturate
import Egrind.Solvers
import Egrind.Split

/-!
# `egrind` tactic

`egrind` reifies the goal and its hypotheses onto **one** egg e-graph at elaboration time,
saturates with rules sourced from Lean/`@[grind]` equational theorems plus the local equality
hypotheses (asserted as ground rewrites), and — when egg proves the sides equal — reconstructs a
**kernel-checked** proof from egg's explanation by replaying the rewrite chain onto the real
goal term (see `Egrind.Reconstruct`). No trusted oracle: the kernel checks the result.

Three closing shapes, mirroring grind:
- an **equality** goal `lhs = rhs` closed directly by egg's derivation;
- any goal closed by **refutation** — a disequality hypothesis `a ≠ b` contradicted because egg
  makes `a` and `b` equal, yielding `False`;
- a **case split** (M5: grind-parity selection over `∨` hypotheses, `[grind cases]` inductives,
  `ite`/`dite` conditions, `match` applications, and `splitImp` antecedents — see
  `Egrind.Split`), recursing into each branch under grind's split budget (`splits := n`).

All ground terms are reified in one shared run, so a free variable reifies to the same egg symbol
everywhere (atom names are assigned in encounter order, so separate runs would disagree).
-/

open Lean Meta Elab Tactic

namespace Egrind

private def hasModuleEquality : MetaM Bool := do
  (← getLCtx).anyM fun ldecl => do
    if ldecl.isImplementationDetail then return false
    let hty ← instantiateMVars ldecl.type
    let some (_, a, b) := hty.eq? | return false
    let type ← inferType a
    if type.isConstOf ``Nat || type.isConstOf ``Int then return false
    return #[a, b].any fun e =>
      (e.find? fun sub => sub.isAppOf ``HSMul.hSMul).isSome

/-- Equivalent propositions have heterogeneously equal `Decidable` witnesses: after
`propext`, both witnesses inhabit one subsingleton type. -/
theorem decidableHEqOfIff {p q : Prop} (hp : Decidable p) (hq : Decidable q)
    (h : p ↔ q) : HEq hp hq := by
  cases propext h
  exact heq_of_eq (Subsingleton.elim _ _)

/-- Equality after transport yields heterogeneous equality before transport. -/
theorem heqOfCastEq {alpha beta : Sort u} (h : alpha = beta) (a : alpha) (b : beta)
    (hab : h ▸ a = b) : HEq a b := by
  cases h
  exact heq_of_eq hab

/-- The first local hypothesis a **non-branching** `cases` can decompose: a conjunction,
existential, or iff (single-constructor `Prop` structures); a **0-constructor** inductive
(`False`, `Empty` — `cases` closes the goal outright); or an `[grind cases eager]`-tagged
single-constructor non-recursive inductive (grind's eager intro splits). Destructuring exposes
the components to the solvers, the egg reifier, and the E-match loop (`h : A ∧ B` is opaque to
all three until split into `h.1`/`h.2`). -/
def findDestructHyp (goal : MVarId) : MetaM (Option FVarId) := goal.withContext do
  let casesTypes ← grindCasesTypes
  let env ← getEnv
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``Iff 2 then
      return some ldecl.fvarId
    if let .const declName _ := ty.getAppFn then
      if declName == ``True then continue   -- nothing to expose
      if let some (.inductInfo info) := env.find? declName then
        if info.ctors.length == 0 then return some ldecl.fvarId
        -- Fixed-width types the M12 site bridge owns must not be eagerly destructured: the
        -- `⟨val, isLt⟩` spelling duplicates every bridged fact under a second atom identity
        -- (and drags the `isLt` proof into reification).
        if fixedWidthTypes.contains declName then continue
        if info.ctors.length == 1 && !info.isRec &&
            (casesTypes.isEagerSplit declName || Lean.Meta.Grind.isBuiltinEagerCases declName) then
          return some ldecl.fvarId
  return none

/-- Which vendored theory solvers `egrind` may use. Mirrors grind's `-order`/`-ac`/`-ring`/
`-linarith`/`-lia` disable flags: a flag turns the corresponding solver off (all on by default). -/
structure Enabled where
  order    : Bool := true
  ac       : Bool := true
  ring     : Bool := true
  linarith : Bool := true
  lia      : Bool := true
  deriving Inhabited, Repr

/-- The config-derived parameters `egrindCore` threads through its recursion unchanged. -/
structure Params where
  caps         : EggCaps := {}
  en           : Enabled := {}
  onlyLocal    : Bool := false
  extras       : List Name := []
  erased       : NameSet := {}
  /-- Definitions explicitly named in brackets, before expansion to their equation lemmas. -/
  explicitDefs : NameSet := {}
  /-- Inductive predicates named as tactic arguments (`egrind [HasType]`): case-split on
  hypotheses of these, exactly as `[grind cases]`-tagged types (grind's behavior). -/
  casesExtra   : NameSet := {}
  /-- grind's `splitIte`: case-split on `ite`/`dite` conditions. -/
  splitIte     : Bool := true
  /-- grind's `splitImp`: case-split on propositional implication antecedents. -/
  splitImp     : Bool := false
  /-- grind's `splitIndPred`: case-split on inductive-predicate hypotheses. -/
  splitIndPred : Bool := false
  /-- grind's `Config.gen`: maximum E-match generation (egrind: saturation rounds). -/
  maxGen       : Nat := 8
  /-- grind's `Config.instances`: maximum E-match instances per branch. -/
  maxInstances : Nat := 1000
  /-- grind's normalization pipeline (M6): the simp context (`normExt` + grind's config) and
  simprocs (`pushNot`, `Simp.Arith`, …) built once per tactic call by `Grind.getSimpContext`/
  `Grind.getSimprocs`. `none` disables fact normalization. -/
  norm? : Option (Simp.Context × Simp.SimprocsArray) := none
  /-- Sites already seeded this tactic call (div/mod, sizeOf, sub/natAbs/toNat blocks):
  recursions skip them without rebuilding + re-normalizing the facts — the scans ran on
  every branch of every recursion, a measured mathlib-scale tax. -/
  seeded? : Option (IO.Ref (Std.HashSet Expr)) := none
  /-- Cross-round ground-decision cache (M15): closed props' decide results are context-free,
  so one tactic call shares a single cache across rounds AND split branches. -/
  decideCache? : Option (IO.Ref (Std.HashMap Expr (Option (Bool × Expr)))) := none
  /-- The goal as the user wrote it, for error reporting — normalization/`by_contra` may have
  rewritten the live goal into a shape (`False`, a normal form) that would make the failure
  message unrecognizable. -/
  origGoal? : Option Expr := none
  /-- The egg↔solver bridge normalization (rewrite the goal with goal-relevant `@[grind]`
  equations so the theory solvers see egg-normalized forms) ran on this branch — a re-entry guard,
  since it recurses into the full pipeline. -/
  solverPrepDone : Bool := false

/-- A split branch's seeded-sites ref: a fresh ref SNAPSHOTTING the parent's state. Pre-split
sites stay marked (their facts are inherited by every branch — re-deriving them per branch was
pure waste, the grind_9830 budget overrun), while sites seeded inside one branch stay
per-branch (a sibling's fresh context never saw those facts — the v60 leak). -/
def branchSeeded (p : Params) : TacticM (Option (IO.Ref (Std.HashSet Expr))) := do
  match p.seeded? with
  | some ref => pure (some (← IO.mkRef (← ref.get)))
  | none => pure (some (← IO.mkRef {}))

/-- Normalize a fact's type with grind's pipeline, composing the rewrite into the proof.
Runtime-safe: a simp recursion bomb (`Simp.Arith` atom comparison can send `isDefEq` through
structure-wrapped fixed-width arithmetic — `UInt8.sub` → `Nat.modCore` WF recursion on
symbolic args, past `maxRecDepth`) degrades to "unnormalized", never a dead goal. -/
def normFactSafe (nctx : Simp.Context) (nprocs : Simp.SimprocsArray) (pf fty : Expr) :
    MetaM (Expr × Expr) :=
  tryCatchRuntimeEx
    (do
      let (r, _) ← Meta.simp fty nctx nprocs
      if r.expr != fty then
        match r.proof? with
        | some rp => return (← mkAppM ``Eq.mp #[rp, pf], r.expr)
        -- `proof? = none` is a DEFINITIONAL rewrite (rfl-simp), not "unchanged": the type
        -- still moved. Ignoring it desynchronizes the presence check from the M6-normalized
        -- hypothesis, and the derivation re-asserts every round (the grind_9830 loop).
        | none => return (← mkExpectedTypeHint pf r.expr, r.expr)
      pure (pf, fty))
    (fun _ => pure (pf, fty))

/-- Close a `False` goal when a local disequality's equality is definitionally reflexive. -/
private def closeDefeqNe (goal : MVarId) : MetaM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  unless target.isConstOf ``False do return false
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let some eqTy := ty.not? | continue
    unless eqTy.eq?.isSome do continue
    let saved ← saveState
    let eqProof ← mkFreshExprMVar eqTy
    let proved ← tryCatchRuntimeEx
      (try eqProof.mvarId!.applyRfl; pure true catch _ => restoreState saved; pure false)
      (fun _ => do restoreState saved; pure false)
    if proved then
      goal.assign (mkApp ldecl.toExpr eqProof)
      return true
  return false

/-- Remove the marker around a match-overlap condition. Splitter branches carry
`PreMatchCond`; grind normalization changes it to `MatchCond`. Accepting the raw shape keeps
the proof path robust when normalization has already unfolded either marker. -/
private def matchCondBody? (ty : Expr) : Option Expr :=
  if ty.isAppOfArity ``Lean.Grind.PreMatchCond 1 ||
      ty.isAppOfArity ``Lean.Grind.MatchCond 1 then
    some ty.appArg!
  else if Lean.Meta.Grind.isMatchCondCandidate ty then
    some ty
  else if normalized ty then
    some ty
  else
    none
where
  /-- `normExt` rewrites a final `eq → False` into `¬eq`. Preserve match-condition
  recognition across that normalization without accepting arbitrary universal negations. -/
  normalized (e : Expr) : Bool :=
    if let .forallE _ d b _ := e then
      let eqDom := d.eq?.any fun (_, lhs, _) => !lhs.hasLooseBVars
      let heqDom := d.heq?.any fun (_, lhs, _, _) => !lhs.hasLooseBVars
      if eqDom || heqDom then normalized b else b.hasLooseBVar 0 && normalized b
    else if let some p := e.not? then
      (p.eq?.any fun (_, lhs, _) => !lhs.hasLooseBVars) ||
        (p.heq?.any fun (_, lhs, _, _) => !lhs.hasLooseBVars)
    else
      e.isConstOf ``False

/-- Close from an assumed match-overlap condition whose pattern actually matches. This is the
proof-producing half of grind's `MatchCond.tryToProveFalse`: instantiate the pattern variables,
prove every generated Eq/HEq premise by definitional equality, and apply the condition to obtain
`False`. Egg-dependent matches remain for the saturation path; this direct path handles splitter
branches after their discriminant equalities have been substituted. -/
private def closeContradictedMatchCond (goal : MVarId) : MetaM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let some body := matchCondBody? ty | continue
    let saved ← saveState
    let falseProof? ← try
      withNewMCtxDepth do
        let (args, _, result) ← forallMetaTelescopeReducing body
        unless result.isConstOf ``False do return none
        for arg in args do
          let mid := arg.mvarId!
          if ← mid.isAssigned then continue
          let argTy ← instantiateMVars (← inferType arg)
          if let some (_, lhs, rhs) := argTy.eq? then
            unless ← isDefEq lhs rhs do return none
            mid.assign (← mkEqRefl (← instantiateMVars lhs))
          else if let some (_, lhs, _, rhs) := argTy.heq? then
            unless ← isDefEq lhs rhs do return none
            mid.assign (← mkAppM ``HEq.refl #[← instantiateMVars lhs])
        let pf ← instantiateMVars (mkAppN ldecl.toExpr args)
        if ← hasAssignableMVar pf then return none
        unless ← isDefEq (← inferType pf) (mkConst ``False) do return none
        return some pf
    catch _ => pure none
    restoreState saved
    if let some falseProof := falseProof? then
      let proof ← if target.isConstOf ``False then
        mkExpectedTypeHint falseProof target
      else
        mkExpectedTypeHint (← mkAppOptM ``False.elim #[target, falseProof]) target
      goal.assign proof
      return true
  return false

/-- If `n`, used as an `egrind [n]` argument, exposes a matcher, return the name to feed simp so
that matcher reduces. Three shapes, all of which reach a matcher `f.match_i`:
* `n` is a function definition whose body (after peeling lambdas) is a matcher app (`egrind [f]`
  on the def value itself) — return `n`;
* `n` is an equation `∀ …, lhs = rhs` whose `rhs` contains a matcher (`f.eq_def`) — return `n`;
* `n` is a split equation `∀ …, f … = alt` (from `getEqnsFor?`, which is how `egrind [f]` on a
  matcher-defined `f` actually desugars) whose LHS head `f` is a matcher-bodied definition —
  return `f`, so simp gets `f`'s smart-unfolding equations and iota-reduces the match, rather
  than the individual overlap-conditioned split equations. -/
private def providesMatchSimp (n : Name) : MetaM (Option (Name × Bool)) := do
  let env ← getEnv
  let matcherIn (e : Expr) : Bool :=
    (collectSubterms #[e]).any fun sub => (isMatcherAppCore? env sub).isSome
  let defMatcher? (fn : Name) : MetaM Bool := do
    match env.find? fn with
    | some (.defnInfo di) => try lambdaTelescope di.value (fun _ b => pure (matcherIn b)) catch _ => pure false
    | _ => pure false
  -- a bare def with matcher body: simp unfolds it as a declaration (`unfold := true`)
  if ← defMatcher? n then return some (n, true)
  try
    let thm ← mkConstWithFreshMVarLevels n
    forallTelescope (← inferType thm) fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return none
      -- `f.eq_def`: an ordinary equation whose RHS is the matcher — add it as a rewrite
      if matcherIn rhs then return some (n, false)
      -- `f.eq_i` split equation: install the parent def's smart-unfolding instead
      match lhs.getAppFn with
      | .const fn _ => if ← defMatcher? fn then return some (fn, true) else return none
      | _ => return none
  catch _ => return none

/-- A simp context installing the smart-unfolding of every extra that exposes a matcher (see
`providesMatchSimp`). `egrind [f]`/`[f.eq_def]` must expose that matcher to `casesMatch`;
installing the equation only in egg leaves the syntactic split scan staring at `f args`. -/
private def explicitMatchSimpContext? (p : Params) : MetaM (Option Simp.Context) := do
  let mut thms : SimpTheorems := {}
  let mut added : NameSet := {}
  for n in p.extras do
    if p.erased.contains n then continue
    if let some (m, unfold) ← providesMatchSimp n then
      unless added.contains m do
        thms ← if unfold then thms.addDeclToUnfold m else thms.addConst m
        added := added.insert m
  if added.isEmpty then return none
  return some (← Simp.mkContext (simpTheorems := #[thms]))

/-- Instantiate one relevant tagged `Iff` that exposes an order proposition hidden behind a
local negation. This is the bounded proof-level exchange from the grind DB to theory solvers. -/
private def deriveNegatedOrderAlias (goal : MVarId) (p : Params) : MetaM (Option (Expr × Expr)) :=
    goal.withContext do
  let lctx ← getLCtx
  for hdecl in lctx do
    if hdecl.isImplementationDetail then continue
    let hty ← instantiateMVars hdecl.type
    let some source := hty.not? | continue
    let gathered ← if p.onlyLocal then pure [] else gatherGrindEqLemmas (appHeads source)
    let names := (p.extras ++ gathered).take 32
    for n in names do
      if p.erased.contains n then continue
      let saved ← saveState
      let result ← try
        let thm ← mkConstWithFreshMVarLevels n
        let (args, _, concl) ← forallMetaTelescope (← inferType thm)
        let some (lhs, rhs) := concl.iff? | return none
        let trySide (src dst : Expr) (forward : Bool) : MetaM (Option (Expr × Expr)) := do
          unless ← isDefEq src source do return none
          let dst ← instantiateMVars dst
          unless dst.isAppOfArity ``LE.le 4 || dst.isAppOfArity ``LT.lt 4 ||
              dst.isAppOfArity ``GE.ge 4 || dst.isAppOfArity ``GT.gt 4 do return none
          let notDst := mkNot dst
          if let some ref := p.seeded? then
            if (← ref.get).contains notDst then return none
          let duplicate ← lctx.anyM fun d => do
            if d.isImplementationDetail then return false
            return (← instantiateMVars d.type) == notDst
          if duplicate then return none
          let iffPf ← instantiateMVars (mkAppN thm args)
          let pf ← withLocalDeclD `h dst fun h => do
            let srcPf ← if forward then
                mkAppM ``Iff.mp #[iffPf, h]
              else
                mkAppM ``Iff.mpr #[iffPf, h]
            mkLambdaFVars #[h] (mkApp hdecl.toExpr srcPf)
          if let some ref := p.seeded? then ref.modify (·.insert notDst)
          pure (some (notDst, pf))
        let orientSaved ← saveState
        if let some r ← trySide lhs rhs false then pure (some r)
        else
          restoreState orientSaved
          trySide rhs lhs true
      catch _ => pure none
      if let some r := result then return some r
      restoreState saved
  return none

set_option maxHeartbeats 400000 in
/-- Close `goal`: run grind's refutation preamble (intro/destructure/negation-pushing/modus
ponens), the vendored theory solvers, the egg saturation core, then — if all fail — a
grind-parity **case split** (`Egrind.Split`) and recurse into each branch. `splits` is the
remaining split budget for this branch (grind's `Config.splits`); `resolved` the terms already
split on (grind's `markCaseSplitAsResolved`). -/
partial def egrindCore (goal : MVarId) (p : Params) (splits : Nat := 9)
    (resolved : Array Expr := #[]) : TacticM Unit := do
  -- **Runtime containment** (SAFETY.md discipline): defeq/whnf on structure-wrapped
  -- fixed-width arithmetic (`UInt8.sub` → symbolic `Nat.modCore` WF unfolding) can blow
  -- `maxRecDepth` from many call sites — and the *site* varies run to run with egg's
  -- iteration order. Convert any escaped runtime exception into a regular tactic failure,
  -- so a recursion bomb fails the goal instead of killing elaboration.
  tryCatchRuntimeEx (egrindCoreGo goal p splits resolved)
    (fun e => do
      if e.isRuntime then throwError "egrind: internal limit reached ({e.toMessageData})"
      else throw e)
where egrindCoreGo (goal : MVarId) (p : Params) (splits : Nat)
    (resolved : Array Expr) : TacticM Unit := do

  -- M3: grind's vendored theory solvers on the egg-backed shim (Order, AC, CommRing, linarith, cutsat).
  -- Each is gated by an `Enabled` flag (grind's `-order`/`-ac`/`-ring`/`-linarith`/`-lia` parity).
  --
  -- **Performance (M4):** the theory solvers run *before* the egg saturation core. Each solver
  -- guard is a cheap local-context scan that bails immediately when the goal isn't of its shape
  -- (`collectOrderHyps`/… → `none`), and a solver's own e-graph needs (the equality exchange) are
  -- self-contained. So on a congruence/equational goal every solver falls through in microseconds
  -- and `trySaturateClose` runs exactly as before — no completeness change. But on a *theory* goal
  -- (order/AC/ring/linarith/lia — the arithmetic fragment that dominates real grind corpora) the
  -- solver closes it directly and we **skip the whole egg round-trip** (`trySaturateClose` gathers
  -- the goal-relevant `@[grind]` DB, builds rule sets, reifies, and saturates on every call — the
  -- cost FINDINGS measured as egrind's ~14× overhead). The egg core never closed these goals
  -- anyway (it fails, then the solver fires), so running it first was pure waste.
  --
  -- **Elab-time safety (M4).** A vendored solver reaches native code through grind's cross-file
  -- `@[extern]`/`@[export]` forward-declaration trick (cutsat especially: `mkVar`/`assert_le`/…).
  -- Those symbols resolve only when Egrind's compiled lib is loaded — automatic under `lake build`,
  -- but *absent* under a bare `lean --load-dynlib` that loads only the Rust FFI. A missing native
  -- impl then throws an exception that, uncaught, **aborts elaboration** (`libc++abi: terminating`)
  -- rather than failing the tactic. `attempt` catches any solver exception and degrades it to "did
  -- not close", so egrind falls through to the next path (or a clean error) instead of crashing —
  -- the same fail-cleanly guarantee the Rust `catch_unwind` gives the egg core. Never unsound: a
  -- caught solver only ever means a goal *doesn't* close, never a wrong proof.
  let attempt (name : String) (tac : MetaM Bool) : TacticM Bool := do
    -- `tryCatchRuntimeEx`: a solver-internal recursion/heartbeat bomb (`maxRecDepth` is a
    -- *runtime* exception plain `catch` skips) degrades to "solver skipped", not a dead goal.
    tryCatchRuntimeEx
      (try
        if ← tac then trace[Egrind] "closed by the {name} solver"; return true
        return false
      catch e =>
        trace[Egrind] "the {name} solver was skipped ({e.toMessageData})"
        return false)
      (fun e => do
        trace[Egrind] "the {name} solver died ({e.toMessageData})"
        return false)
  -- **grind's refutation preamble** (coverage, M4+): grind intros the goal's binders, negates
  -- what remains, and destructures propositional structure before saturating; without this,
  -- any `∀`/`→`/`¬`/`≠`/`∧`/`↔` goal — the modal corpus/mathlib failure shape — never even
  -- reaches the solvers. Each step strictly shrinks the goal/hypothesis structure, so the
  -- recursion terminates. All steps are ordinary sound tactic moves (`intro`, `cases`,
  -- `And.intro`/`Iff.intro`, `Classical.byContradiction` — an axiom grind also uses).
  -- 1. `∀ x, P` / `A → B` / `¬P` / `a ≠ b`: introduce binders (hypotheses enrich every path).
  -- `Not`/`Ne` are plain defs `intros` won't peel — `change` to their arrow unfolding first.
  let goal ← goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    if tgt.isAppOfArity ``Not 1 || tgt.isAppOfArity ``Ne 3 ||
        tgt.isAppOfArity ``Function.Injective 3 then
      goal.change (← whnfD tgt)
    else pure goal
  let (intd, goal) ← goal.intros
  if intd.size > 0 then
    trace[Egrind] "introduced {intd.size} binder(s)"
    egrindCore goal p splits resolved
    return
  -- A definition named explicitly by the user should unfold when it is the target's head.
  -- Static egg equations cannot expose binders hidden behind a proposition abbreviation.
  let explicitHeadGoal? ← goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some head := target.getAppFn.constName? | return none
    unless p.explicitDefs.contains head && !p.erased.contains head do return none
    let unfolded? ← tryCatchRuntimeEx
      (do
        let unfolded ← whnfD target
        if unfolded == target then pure none else pure (some unfolded))
      (fun _ => pure none)
    let some unfolded := unfolded? | return none
    some <$> goal.change unfolded
  if let some goal' := explicitHeadGoal? then
    trace[Egrind] "unfolded an explicitly named target definition"
    egrindCore goal' p splits resolved
    return
  -- **Positive `Prod.Lex` goal** (`grind_lex`): a lexicographic goal `Prod.Lex r s p q` is a
  -- *positive* inductive Prop the refutation path negates but never unfolds, so its `@[grind]`
  -- characterisation `Prod.lex_def` (`⟺ r p.1 q.1 ∨ (p.1 = q.1 ∧ s p.2 q.2)`) never reaches the
  -- goal. Rewrite the goal by it here: the resulting disjunction (with the relation lambdas
  -- beta-reduced by the reifier) is an ordinary split/arith goal egrind already closes. Sound —
  -- `rewrite` justifies the change by `Prod.lex_def` itself, kernel-checked.
  let lexGoal? ← goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOf ``Prod.Lex do return none
    tryCatchRuntimeEx
      (do
        let pf ← mkConstWithFreshMVarLevels ``Prod.lex_def
        let r ← goal.rewrite target pf
        let g' ← goal.replaceTargetEq r.eNew r.eqProof
        pure (some g'))
      (fun _ => pure none)
  if let some goal' := lexGoal? then
    trace[Egrind] "rewrote a positive Prod.Lex goal via Prod.lex_def"
    egrindCore goal' p splits resolved
    return
  -- Use Lean's `rfl` implementation before normalization or reification. Unlike a bare
  -- `isDefEq`, `applyRfl` uses guarded approximate definitional equality and therefore unfolds
  -- regular recursive equations such as `f 0 = 0`. Failed attempts restore all metavariables.
  let rflClosed ← goal.withContext do
    let saved ← saveState
    tryCatchRuntimeEx
      (try
        goal.applyRfl
        pure true
       catch _ =>
        restoreState saved
        pure false)
      (fun _ => do
        restoreState saved
        pure false)
  if rflClosed then
    trace[Egrind] "closed by reflexivity"
    return
  -- Substitution can turn a local disequality into `t ≠ t` only definitionally. Close it
  -- with the same guarded reflexivity procedure used for equality targets.
  let defeqNeClosed ← closeDefeqNe goal
  if defeqNeClosed then
    trace[Egrind] "closed by a definitionally reflexive disequality"
    return
  -- Dependent transport closure must run before type-equality substitution: substituting the
  -- type can leave an opaque `Eq.rec` proof term that shape-preserving normalization keeps.
  let castHEqClosed ← goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    let some (_, lhs, _, rhs) := tgt.heq? | return false
    for hdecl in ← getLCtx do
      if hdecl.isImplementationDetail then continue
      let hty ← instantiateMVars hdecl.type
      unless hty.eq?.isSome do continue
      for habDecl in ← getLCtx do
        if habDecl.isImplementationDetail || habDecl.fvarId == hdecl.fvarId then continue
        let pf? ← try
          let pf ← mkAppM ``Egrind.heqOfCastEq
            #[hdecl.toExpr, lhs, rhs, habDecl.toExpr]
          let pty ← inferType pf
          if ← isDefEq pty tgt then pure (some pf) else pure none
        catch _ => pure none
        if let some pf := pf? then
          goal.assign (← mkExpectedTypeHint pf tgt)
          return true
    return false
  if castHEqClosed then
    trace[Egrind] "closed heterogeneous transport equality"
    return
  -- **Subtype property extraction** (`grind_clear_error`): a projected `t : {x // P x}` carries its
  -- proof field `t.property : P t.val`; materialize it so a goal that follows from it closes. Gated
  -- to `Subtype` and to non-equality/non-`False` goals (a structure equality closes through the
  -- eta/ext path, which the extra proof-field fact perturbs — `grind_etaStruct`). The re-injection
  -- guard is `isDefEq` (not structural `==`): `mkProjection`/`inferType` produce a different
  -- property-type *spelling* each round, so a `==` guard re-injects forever and burns `whnf` on the
  -- recursive `incList`; `isDefEq` recognises the already-present hypothesis and stops after one pass.
  let subtypeProps ← goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    if target.eq?.isSome || target.isConstOf ``False then return #[]
    let mut existing : Array Expr := #[]
    for ldecl in ← getLCtx do
      unless ldecl.isImplementationDetail do existing := existing.push (← instantiateMVars ldecl.type)
    let heads ← Egrind.projectedTerms (existing.push target)
    let mut out : Array (Expr × Expr) := #[]
    let mut seen : Std.HashSet Expr := {}
    for t in heads do
      if seen.contains t then continue
      seen := seen.insert t
      let ty ← try instantiateMVars (← inferType t) catch _ => continue
      unless ty.isAppOf ``Subtype do continue
      let fe? ← try
        let pf ← Meta.mkProjection t `property
        let pty ← instantiateMVars (← inferType pf)
        let dup ← existing.anyM (fun e => try isDefEq e pty catch _ => pure false)
        if dup then pure none else pure (some (pf, pty))
      catch _ => pure none
      if let some fe := fe? then out := out.push fe
    pure out
  if !subtypeProps.isEmpty then
    let (_, goal') ← goal.assertHypotheses (subtypeProps.map fun (pf, ty) =>
      { userName := `hprop, type := ty, value := pf })
    trace[Egrind] "materialized {subtypeProps.size} subtype propert(ies)"
    egrindCore goal' p splits resolved
    return
  -- 1a. **grind's normalization** (M6): rewrite the goal and every propositional hypothesis
  -- with grind's own pipeline — the `normExt` simp set plus grind's simprocs (`pushNot`,
  -- `Simp.Arith` int/nat normal forms, `GE`/`GT`/`Ne` unfolding, …), reached through the
  -- toolchain's *public* `Grind.getSimpContext`/`Grind.getSimprocs`. Every rewrite carries a
  -- simp proof (`applySimpResultTo…` composes it into the goal), so soundness is untouched.
  -- simp is a fixpoint, so on re-entry nothing changes and the recursion terminates.
  -- Top-level order constraints are exempt: `Simp.Arith` would linearize `a ≤ b` into its
  -- `p ≤ 0` normal form, whose proof no longer has the edge shape the vendored Order solver's
  -- proof composition needs (and egrind's cutsat driver already self-normalizes raw `≤`/`<`).
  -- Everything else — `GE`/`GT`/`Ne` unfolding, `¬`-pushing, `Nat.succ`, ground reduction —
  -- normalizes as in grind.
  let isOrderShaped : Expr → Bool := fun ty =>
    ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4
  -- Congruence-shaped equalities also keep their form: `Simp.Arith` would linearize
  -- `f a = f b` into `f a + -1 * f b = 0`, hiding the merge from congruence closure (and from
  -- the injectivity propagator). Only equalities whose *both* sides are arithmetic-headed
  -- (operators/literals/casts — the solver-shaped facts) are linearized.
  let arithHead : Expr → Bool := fun e =>
    e.isAppOf ``HAdd.hAdd || e.isAppOf ``HSub.hSub || e.isAppOf ``HMul.hMul ||
    e.isAppOf ``HDiv.hDiv || e.isAppOf ``HMod.hMod || e.isAppOf ``HPow.hPow ||
    e.isAppOf ``Neg.neg || e.isAppOf ``OfNat.ofNat || e.isAppOf ``Nat.cast ||
    e.isAppOf ``NatCast.natCast || e.isAppOf ``IntCast.intCast ||
    e.isAppOf ``Int.cast || e.isAppOf ``Int.ofNat || e.isRawNatLit
  let hasTransport : Expr → Bool := fun e =>
    (e.find? fun sub => sub.isAppOf ``Eq.rec || sub.isAppOf ``cast).isSome
  let hasComputationalRedex : Expr → Bool := fun e =>
    (e.find? fun sub =>
      sub.isApp &&
        (sub.getAppFn.isLambda || sub.getAppFn.isConstOf ``ite ||
          sub.getAppFn.isConstOf ``dite ||
          (sub.getAppFn.isConstOf ``getElem &&
            sub.getAppArgs.any (fun arg => arg.isAppOf ``HAppend.hAppend)))).isSome
  let keepShape : Expr → Bool := fun ty =>
    isOrderShaped ty ||
    (match ty.eq? with
     | some (_, l, r) => !(arithHead l || arithHead r) && !hasTransport ty &&
         !hasComputationalRedex ty
       -- neither side arithmetic/transport: pure congruence
     | none => false)
  -- Rewrite `take xs.length xs` before ordinary simp can normalize the length subterm and hide
  -- the theorem's left-hand side. This is a top-down, strictly shrinking structural reduction.
  let takeLengthGoal? ← goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    unless (target.find? fun e => e.isAppOf ``List.take).isSome do return none
    let saved ← saveState
    let rewritten? ← tryCatchRuntimeEx
      (try
        let thm ← mkConstWithFreshMVarLevels ``List.take_length
        let (args, _, _) ← forallMetaTelescope (← inferType thm)
        let r ← goal.rewrite target (mkAppN thm args) false
        if r.eNew == target then pure none
        else some <$> goal.replaceTargetEq r.eNew r.eqProof
       catch _ => pure none)
      (fun _ => pure none)
    if rewritten?.isNone then restoreState saved
    pure rewritten?
  if let some goal' := takeLengthGoal? then
    trace[Egrind] "simplified List.take at its exact length"
    egrindCore goal' p splits resolved
    return
  -- Grind's normalization set is intentionally smaller than ordinary `simp`. For a target
  -- containing an actual beta/`ite` redex or indexing directly into an append, run the standard
  -- simp set first. This handles over-applied function-valued conditionals and dependent
  -- `getElem` proofs before the flat application reifier sees them.
  let computationalTarget ← goal.withContext do
    instantiateMVars (← goal.getType)
  if hasComputationalRedex computationalTarget then
    let simpCtx ← goal.withContext do Simp.Context.mkDefault
    let simplified? ← tryCatchRuntimeEx
      (do
        -- Include proposition hypotheses so a condition split immediately reduces the
        -- corresponding `ite`/`dite`, including function-valued over-applications.
        let (res, _) ← simpTargetStar goal simpCtx
        pure (some res))
      (fun _ => pure none)
    if let some res := simplified? then
      match res with
      | .closed =>
        trace[Egrind] "computational simplification closed the goal"
        return
      | .modified goal' =>
        let after ← goal'.withContext do instantiateMVars (← goal'.getType)
        if after != computationalTarget then
          trace[Egrind] "simplified target redexes"
          egrindCore goal' p splits resolved
          return
      | .noChange => pure ()
  -- Preserve the surface proposition spelling long enough to use a tagged `Iff` as an
  -- order bridge. The normalization pass below may unfold `Not`/membership wrappers.
  if let some (ty, pf) ← deriveNegatedOrderAlias goal p then
    trace[Egrind] "exposing a negated order fact through a tagged equivalence: {ty}"
    let goal ← goal.assert `hord ty pf
    let (_, goal) ← goal.intro1P
    egrindCore goal p splits resolved
    return
  -- A positive `Iff` goal is grind's `constructor`-into-two-implications: each direction's
  -- premise becomes an ordinary fact, and a false premise (e.g. `map f [] = b :: l₂`, false by
  -- `map_nil` + the `nil ≠ cons` clash) closes that direction by refutation. Split it *before*
  -- normalization, which otherwise dismantles the `↔` into a shape egg cannot refute. Attempt and
  -- restore: if a direction does not close, fall through to the normalization/refutation path.
  if (← goal.withContext do instantiateMVars (← goal.getType)).iff?.isSome then
    let saved ← saveState
    let ok ← try
      let impGoals ← goal.applyConst ``Iff.intro
      for impGoal in impGoals do
        egrindCore impGoal { p with seeded? := (← branchSeeded p) } splits resolved
      pure true
    catch _ => restoreState saved; pure false
    if ok then
      trace[Egrind] "split a positive Iff goal into its two implications"
      return
  if let some (ctx, procs) := p.norm? then
    let mut goal := goal
    let mut changed := false
    let fvarIds ← goal.withContext do
      let mut a : Array FVarId := #[]
      for ldecl in ← getLCtx do
        unless ldecl.isImplementationDetail do a := a.push ldecl.fvarId
      pure a
    for fid in fvarIds do
      let r? ← goal.withContext do
        let ty ← instantiateMVars (← fid.getDecl).type
        if keepShape ty then return none
        unless ← isProp ty do return none
        -- Runtime-safe: `Simp.Arith` can send `isDefEq`/`whnf` through structure-wrapped
        -- fixed-width arithmetic (`UInt8.sub` → symbolic `Nat.modCore` WF unfolding, past
        -- `maxRecDepth`) — degrade to "not normalized", never a dead goal.
        let r? ← tryCatchRuntimeEx
          (do let (r, _) ← Meta.simp ty ctx procs; pure (some r))
          (fun _ => pure none)
        let some r := r? | return none
        if r.expr == ty then return none
        pure (some r)
      if let some r := r? then
        -- `applySimpResultToLocalDecl` assumes the caller is already inside the goal's local
        -- context (its docstring's contract) — without this, an `intro`'d hypothesis's fvar
        -- is unknown in the ambient context and the call throws.
        match ← goal.withContext <| applySimpResultToLocalDecl goal fid r (mayCloseGoal := true) with
        | none =>
          trace[Egrind] "normalization closed the goal (hypothesis became False)"
          return
        | some (_, goal') => goal := goal'; changed := true
    let tgtBefore ← goal.withContext do instantiateMVars (← goal.getType)
    unless keepShape tgtBefore do
      let (res, _) ← simpTarget goal ctx procs
      match res with
      | none =>
        trace[Egrind] "normalization closed the goal"
        return
      | some goal' =>
        let tgtAfter ← goal'.withContext do instantiateMVars (← goal'.getType)
        if tgtAfter != tgtBefore then changed := true
        goal := goal'
    if changed then
      trace[Egrind] "normalized goal/hypotheses (grind normExt + simprocs)"
      egrindCore goal p splits resolved
      return
  -- `normExt` represents some equivalences as equality between propositions.  Egg can merge
  -- proposition terms, but proving this goal is cheaper and more complete by returning through
  -- `propext` and introducing both implications.  Their premises then become ordinary facts.
  let propEqSplit ← goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    let some (_, lhs, rhs) := tgt.eq? | return false
    unless (← isProp lhs) && (← isProp rhs) do return false
    let iffGoals ← goal.applyConst ``propext
    for iffGoal in iffGoals do
      let impGoals ← iffGoal.applyConst ``Iff.intro
      for impGoal in impGoals do
        egrindCore impGoal { p with seeded? := (← branchSeeded p) } splits resolved
    return true
  if propEqSplit then
    trace[Egrind] "closed proposition equality via propext"
    return
  -- Existential goals often already expose their witness as a local variable (`h : p x`,
  -- goal `∃ i, p i`). Try a bounded set of type-correct locals before refutation. Each trial
  -- removes the existential and sends its predicate through the ordinary pipeline.
  let existsTarget ← goal.withContext do instantiateMVars (← goal.getType)
  if let (``Exists, #[dom, pred]) := existsTarget.getAppFnArgs then
    let candidates ← goal.withContext do
      let mut out : Array Expr := #[]
      for ldecl in ← getLCtx do
        if out.size ≥ 8 then break
        unless ldecl.isImplementationDetail do
          if ← isDefEq (← instantiateMVars ldecl.type) dom then
            out := out.push ldecl.toExpr
      pure out
    for candidate in candidates do
      let saved ← saveState
      let closed ← try
        let sub ← goal.withContext do mkFreshExprMVar (mkApp pred candidate)
        let intro ← goal.withContext do
          mkAppOptM ``Exists.intro #[some dom, some pred, some candidate, some sub]
        goal.assign (← goal.withContext do mkExpectedTypeHint intro existsTarget)
        egrindCore sub.mvarId! { p with seeded? := (← branchSeeded p) } splits resolved
        pure true
      catch _ =>
        restoreState saved
        pure false
      if closed then
        trace[Egrind] "closed an existential goal with a local witness"
        return
  -- 1a′. **Eager substitution** (grind's eq-internalization effect): substitute either a
  -- closed assignment (`p = 1`) or an equality whose variable occurs in another local type.
  -- The latter is essential for dependent applications: `a = b`, `hb : i < b.size`, and
  -- `h : ∀ ha : i < a.size, P a ha` must first align the bound-proof types before proof
  -- irrelevance/congruence can apply. Non-dependent symbolic equalities remain e-graph facts,
  -- preserving their useful atom structure. Each successful substitution removes a variable.
  do
    -- When the call supplies match-definition equations (`egrind [f.eq_def]`), a hypothesis's
    -- match discriminants must become concrete constructors before the match-simp pass can
    -- reduce it (grind gets this from congruence closure: `a`'s e-class holds `mk4 …`). Detect
    -- that such match lemmas are present so we can also substitute *constructor*-headed fvar
    -- equalities (`a = .mk4 y3 y4`), not just closed ones — this is grind's match_eq propagation.
    let matchDefsPresent ← goal.withContext do
      p.extras.anyM fun n => do
        if p.erased.contains n then return false
        return (← providesMatchSimp n).isSome
    let subst? ← goal.withContext do
      (← getLCtx).findDeclM? fun ldecl => do
        if ldecl.isImplementationDetail then return none
        let ty ← instantiateMVars ldecl.type
        let some (_, l, r) := ty.eq? | return none
        let endpoint? := if l.isFVar then some l else if r.isFVar then some r else none
        let functionAssignment ← match endpoint? with
          | some endpoint => pure (← whnf (← inferType endpoint)).isForall
          | none => pure false
        let closedAssignment := !functionAssignment &&
          ((l.isFVar && !r.hasFVar && !r.hasExprMVar && !r.isFVar) ||
           (r.isFVar && !l.hasFVar && !l.hasExprMVar && !l.isFVar))
        let dependentAssignment ← do
          let fid? := if l.isFVar then some l.fvarId! else if r.isFVar then some r.fvarId! else none
          match fid? with
          | none => pure false
          | some fid => pure <| (← getLCtx).any fun other =>
              other.fvarId != ldecl.fvarId && other.type.isForall && other.type.containsFVar fid
        let constructorAssignment ← do
          let rhs? := if l.isFVar then some r else if r.isFVar then some l else none
          let some rhs := rhs? | pure false
          if rhs.isAppOfArity ``HAdd.hAdd 6 && rhs.getAppArgs[5]!.rawNatLit? == some 1 then
            pure true
          else
            let rhsW ← whnf rhs
            if rhsW.isAppOfArity ``Nat.succ 1 then pure true
            -- Data-constructor assignment feeding a match: substitute so the exposed matcher
            -- can decide its discriminant. Gated to `egrind [f.eq_def]` calls to keep symbolic
            -- constructor equalities on the e-graph path in the ordinary (no match-def) case.
            else if matchDefsPresent then
              match rhsW.getAppFn with
              | .const n _ => pure ((← getEnv).find? n matches some (.ctorInfo _))
              | _ => pure false
            else pure false
        let targetDepends ← do
          let tgt ← instantiateMVars (← goal.getType)
          -- Equality induction can be expensive for composite indices (`[n] = [m]`). The
          -- required cast-normalization case is variable-to-variable transport.
          let endpointFid? :=
            if l.isFVar then some l.fvarId! else if r.isFVar then some r.fvarId! else none
          pure <| endpointFid?.any tgt.containsFVar
        -- Equalities between type variables are always substitution facts. They are the
        -- kernel transport behind `h ▸ a = b → HEq a b` and should not enter the untyped
        -- e-graph as ordinary data equalities.
        let typeAssignment ← do
          let endpoint? := if l.isFVar then some l else if r.isFVar then some r else none
          match endpoint? with
          | none => pure false
          | some endpoint =>
            match ← whnf (← inferType endpoint) with
            | .sort _ => pure true
            | _ => pure false
        if closedAssignment || dependentAssignment || constructorAssignment || targetDepends ||
            typeAssignment then
          return some (ldecl.fvarId, closedAssignment, targetDepends)
        return none
    if let some (fid, wasClosed, targetDepends) := subst? then
      if targetDepends then
        let subs? ← try pure (some (← goal.cases fid)) catch _ => pure none
        if let some subs := subs? then
          trace[Egrind] "eliminated a target-dependent equality hypothesis"
          for sub in subs do egrindCore sub.mvarId p splits resolved
          return
      let goal? ← try pure (some (← Lean.Meta.subst goal fid)) catch _ => pure none
      if let some goal' := goal? then
        if wasClosed then
          trace[Egrind] "substituted a closed-equality hypothesis"
        else
          trace[Egrind] "substituted a dependent-equality hypothesis"
        egrindCore goal' p splits resolved
        return
  -- Explicit match-definition equations must become syntax before split discovery. Egg has
  -- the same equality, but its extracted representative normally remains the shorter `f args`,
  -- so a later subterm scan cannot discover the matcher application. Use only equations whose
  -- RHS actually contains a matcher; ordinary tactic-argument lemmas stay on the E-match path.
  if let some simpCtx ← goal.withContext (explicitMatchSimpContext? p) then
    let exposed? : Option (Bool × Option MVarId) ← tryCatchRuntimeEx
      (do
        let mut goal := goal
        let mut changed := false
        let fvarIds ← goal.withContext do
          let mut out : Array FVarId := #[]
          for ldecl in ← getLCtx do
            unless ldecl.isImplementationDetail do out := out.push ldecl.fvarId
          pure out
        for fid in fvarIds do
          let r? ← goal.withContext do
            let ty ← instantiateMVars (← fid.getDecl).type
            unless ← isProp ty do return none
            let (r, _) ← Meta.simp ty simpCtx
            if r.expr == ty then return none
            return some r
          if let some r := r? then
            match ← goal.withContext <|
                applySimpResultToLocalDecl goal fid r (mayCloseGoal := true) with
            | none => return some (true, none)
            | some (_, goal') => goal := goal'; changed := true
        let targetBefore ← goal.withContext do instantiateMVars (← goal.getType)
        match ← simpTarget goal simpCtx with
        | (none, _) => return some (true, none)
        | (some goal', _) =>
          let targetAfter ← goal'.withContext do instantiateMVars (← goal'.getType)
          if targetAfter != targetBefore then changed := true
          return some (changed, some goal'))
      (fun _ => pure none)
    if let some (changed, goal?) := exposed? then
      match goal? with
      | none =>
        trace[Egrind] "explicit match-definition simplification closed the goal"
        return
      | some goal' => if changed then
        trace[Egrind] "exposed an explicit match definition"
        egrindCore goal' p splits resolved
        return
  -- In a default matcher branch, an assumed overlap condition can itself be inconsistent
  -- with the substituted discriminant (`a :: as` cannot satisfy the branch's "not cons"
  -- condition). Close it before paying any solver or saturation cost.
  if ← closeContradictedMatchCond goal then
    trace[Egrind] "closed from a contradicted match-overlap condition"
    return
  -- 1a″. Specialize a local universal/implication directly when `apply` leaves only goals
  -- already present in the context. This covers dependent proof arguments after substitution:
  -- `h : ∀ ha : i < a.size, P a ha` applied to `P a hb`, with proof irrelevance handling
  -- the particular bound proof. Failed attempts restore the metavariable state exactly.
  let specialized ← goal.withContext do
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      unless ty.isForall && (← isProp ty) do continue
      let s ← saveState
      let attempt : MetaM Bool := do
        let solveAssumption : MVarId → MetaM Bool := fun g => do
          try
            g.assumption
            return true
          catch _ => return false
        try
          let subgoals ← goal.apply ldecl.toExpr
          return ← subgoals.allM solveAssumption
        catch _ => return false
      let ok ← attempt
      if ok then return true
      restoreState s
    return false
  if specialized then
    trace[Egrind] "closed by specializing a local hypothesis"
    return
  -- Materialize one data-quantified local proposition at a type-correct local argument.
  -- This exposes facts hidden behind definitions (`h : ∀ x, A (p x) (q x)` with
  -- `A p q := p ∧ q`). It also materializes a target-relevant order bound; theory solvers
  -- cannot otherwise see a bound hidden behind `∀ i`.
  let localInstance? ← goal.withContext do
    let lctx ← getLCtx
    let target ← instantiateMVars (← goal.getType)
    let targetSites : Std.HashSet Expr :=
      (collectSubterms #[target]).foldl (fun sites e => sites.insert e) {}
    let mut existing : Array Expr := #[]
    for d in lctx do
      unless d.isImplementationDetail do existing := existing.push d.type
    for ruleDecl in lctx do
      if ruleDecl.isImplementationDetail then continue
      let ruleTy ← instantiateMVars ruleDecl.type
      let .forallE _ dom body _ := ruleTy | continue
      if ← isProp dom then continue
      if body.isForall then continue
      for argDecl in lctx do
        if argDecl.isImplementationDetail || argDecl.fvarId == ruleDecl.fvarId then continue
        if ← isDefEq (← instantiateMVars argDecl.type) dom then
          let pf := mkApp ruleDecl.toExpr argDecl.toExpr
          let ty ← instantiateMVars (← inferType pf)
          let unfolded ← whnf ty
          let structured := unfolded.isAppOfArity ``And 2 || unfolded.isAppOfArity ``Exists 2 ||
            unfolded.isAppOfArity ``Iff 2
          let orderBound := ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4
          let targetRelevant := orderBound && (collectSubterms #[ty]).any targetSites.contains
          unless structured || targetRelevant do continue
          if (← isProp ty) && !existing.contains ty then return some (pf, ty)
    return none
  if let some (pf, ty) := localInstance? then
    trace[Egrind] "specializing a local universal fact: {ty}"
    let goal ← goal.assert `hspec ty pf
    let (_, goal) ← goal.intro1P
    egrindCore goal p splits resolved
    return
  -- Specialize a local equality between functions at a canonical inhabited argument.
  -- Congruence then exposes proposition/data equalities hidden under singleton-like domains.
  let funEqInstance? ← goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let lctx ← getLCtx
    let mut relevantSites : Array Expr := #[target]
    let mut existing : Array Expr := #[]
    for d in lctx do
      unless d.isImplementationDetail do
        let ty ← instantiateMVars d.type
        existing := existing.push ty
        relevantSites := relevantSites.push ty
    for eqDecl in lctx do
      if eqDecl.isImplementationDetail then continue
      if resolved.contains eqDecl.toExpr then continue
      let eqTy ← instantiateMVars eqDecl.type
      let some (_, lhs, rhs) := eqTy.eq? | continue
      let lhsTy ← whnf (← inferType lhs)
      let .forallE _ dom _ _ := lhsTy | continue
      let mut targetArg? : Option Expr := none
      let nextArg? (base sub : Expr) : Option Expr :=
        if sub.isApp && sub.getAppFn == base.getAppFn then
          let baseArgs := base.getAppArgs
          let subArgs := sub.getAppArgs
          if baseArgs.size < subArgs.size &&
              (List.range baseArgs.size).all (fun i => baseArgs[i]! == subArgs[i]!) then
            subArgs[baseArgs.size]?
          else none
        else none
      for sub in collectSubterms relevantSites do
        if targetArg?.isNone then targetArg? := nextArg? lhs sub <|> nextArg? rhs sub
      let arg ← match targetArg? with
        | some arg => pure arg
        | none =>
          -- The canonical fallback is useful for equality/congruence goals, but creates
          -- irrelevant instances on unrelated propositions and order targets.
          unless target.eq?.isSome do continue
          let instTy ← mkAppM ``Inhabited #[dom]
          let .some inst ← trySynthInstance instTy | continue
          mkAppOptM ``Inhabited.default #[some dom, some inst]
      let pf ← mkAppM ``congrFun #[eqDecl.toExpr, arg]
      let ty ← instantiateMVars (← inferType pf)
      unless existing.contains ty do return some (pf, ty, eqDecl.toExpr)
    return none
  if let some (pf, ty, source) := funEqInstance? then
    trace[Egrind] "specializing a function equality: {ty}"
    let goal ← goal.assert `hfun ty pf
    let (_, goal) ← goal.intro1P
    egrindCore goal p splits (resolved.push source)
    return
  -- 1a‴. Any two inhabitants of a subsingleton type are equal. This is grind's
  -- proof/subsingleton congruence floor (`Decidable p` is the corpus case).
  let subsingletonClosed ← goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    let some (_, lhs, rhs) := tgt.eq? | return false
    try
      let pf ← mkAppM ``Subsingleton.elim #[lhs, rhs]
      goal.assign (← mkExpectedTypeHint pf tgt)
      return true
    catch _ => return false
  if subsingletonClosed then
    trace[Egrind] "closed by subsingleton elimination"
    return
  -- `Decidable` witnesses are subsingletons even when their proposition indices differ.
  -- Reduce heterogeneous equality to the corresponding proposition equivalence.
  let decidableHEq ← goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    let some (_, lhs, _, rhs) := tgt.heq? | return false
    let lhsTy ← inferType lhs
    let rhsTy ← inferType rhs
    unless lhsTy.isAppOfArity ``Decidable 1 && rhsTy.isAppOfArity ``Decidable 1 do return false
    try
      let subgoals ← goal.apply (mkConst ``Egrind.decidableHEqOfIff)
      for subgoal in subgoals do egrindCore subgoal p splits resolved
      return true
    catch _ => return false
  if decidableHEq then
    trace[Egrind] "closed Decidable HEq via proposition equivalence"
    return
  -- 1a‵. Eliminate a local HEq when one of its endpoints occurs in the target. `cases`
  -- performs the dependent transport in the kernel and strictly removes the hypothesis.
  let heq? ← goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    (← getLCtx).findDeclM? fun ldecl => do
      if ldecl.isImplementationDetail then return none
      let ty ← instantiateMVars ldecl.type
      let some (_, lhs, _, rhs) := ty.heq? | return none
      if (tgt.find? (· == lhs)).isSome || (tgt.find? (· == rhs)).isSome then
        return some ldecl.fvarId
      return none
  if let some fid := heq? then
    let subs? ← try pure (some (← goal.cases fid)) catch _ => pure none
    if let some subs := subs? then
      trace[Egrind] "eliminating a target-relevant HEq hypothesis"
      for sub in subs do egrindCore sub.mvarId p splits resolved
      return
  -- 1b. push a top-level hypothesis negation inward: `¬(A ∨ B) ↦ ¬A ∧ ¬B`, `¬(A ∧ B) ↦
  -- ¬A ∨ ¬B`, `¬∃ ↦ ∀¬`, `¬∀ ↦ ∃¬` (classical), `¬¬A ↦ A` — the shapes `by_contra` and
  -- nested logic leave behind. Each rewrite pushes the `¬` strictly inward (or removes it),
  -- so this terminates; the results feed the destructure and split steps.
  let pushNeg? ← goal.withContext do
    (← getLCtx).findDeclM? fun ldecl => do
      if ldecl.isImplementationDetail then return none
      let ty ← instantiateMVars ldecl.type
      unless ty.isAppOfArity ``Not 1 do return none
      let arg := ty.appArg!
      let lem? : Option Name :=
        if arg.isAppOfArity ``Not 1 then some ``Classical.not_not
        else if arg.isAppOfArity ``Or 2 then some ``not_or
        else if arg.isAppOfArity ``And 2 then some ``Classical.not_and_iff_not_or_not
        else if arg.isAppOfArity ``Exists 2 then some ``not_exists
        else if arg.isForall then some ``Classical.not_forall
        else none
      return lem?.map ((ldecl.fvarId, ·))
  if let some (fid, lem) := pushNeg? then
    trace[Egrind] "pushing a hypothesis negation inward ({lem})"
    let (pf, pfTy) ← goal.withContext do
      -- Instantiate the iff-lemma's implicit binders with metavariables and unify its LHS with
      -- the hypothesis type *at the current mctx depth* — `mkAppM` unifies at a fresh depth,
      -- where it cannot assign these mvars (`Iff.mp @not_or h` would be rejected).
      let iffPf ← mkConstWithFreshMVarLevels lem
      let (args, _, iffTy) ← forallMetaTelescope (← inferType iffPf)
      let hty ← instantiateMVars (← fid.getDecl).type
      let some (lhs, _) := iffTy.iff?
        | throwError "egrind: internal — negation-pushing lemma {lem} is not an iff"
      unless ← isDefEq lhs hty do
        throwError "egrind: internal — {lem} does not apply to {hty}"
      let pf ← mkAppM ``Iff.mp #[← instantiateMVars (mkAppN iffPf args), .fvar fid]
      pure (← instantiateMVars pf, ← instantiateMVars (← inferType pf))
    let goal ← goal.assert `hneg pfTy pf
    let (_, goal) ← goal.intro1P
    let goal ← goal.clear fid
    egrindCore goal p splits resolved
    return
  -- 2a-pre′. **Eager prop-equality propagation** (grind's iff propagator): a hypothesis
  -- `(A) = (B)` with `A`/`¬A`/`B`/`¬B` present yields the mirrored fact — the integer
  -- solvers read only the local context, and egg's prop-level merge cannot cross to them
  -- (`(z ≥ 1) ~ False` never became the ord fact `¬(z ≥ 1)`). New-fact gating terminates.
  do
    let props ← goal.withContext do
      let mut tys : Array Expr := #[]
      for ldecl in ← getLCtx do
        unless ldecl.isImplementationDetail do
          tys := tys.push (← instantiateMVars ldecl.type)
      let mut out : Array (Expr × Expr) := #[]
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        let some (u, a, b) := ty.eq? | continue
        unless u.isProp do continue
        -- Arith-crossing gate: propagate only when a side is ord-shaped — the pass exists
        -- to carry egg's prop merges to the integer solvers; ungated the lctx² scan doubled
        -- the timeout tail (15 → 28 at v76).
        let ordShaped (e : Expr) : Bool :=
          e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4
            || (e.isAppOfArity ``Not 1 &&
                (e.appArg!.isAppOfArity ``LE.le 4 || e.appArg!.isAppOfArity ``LT.lt 4))
        unless ordShaped a || ordShaped b do continue
        for ldecl2 in ← getLCtx do
          if ldecl2.isImplementationDetail then continue
          let ty2 ← instantiateMVars ldecl2.type
          let pf? ← try
            if ty2 == a then
              -- A → B via h ▸
              pure (some (b, ← mkAppM ``Eq.mp #[ldecl.toExpr, ldecl2.toExpr]))
            else if ty2 == b then
              pure (some (a, ← mkAppM ``Eq.mpr #[ldecl.toExpr, ldecl2.toExpr]))
            else if ty2.isAppOfArity ``Not 1 && ty2.appArg! == a then
              let nb ← withLocalDeclD `hb b fun hb => do
                mkLambdaFVars #[hb] (mkApp ldecl2.toExpr (← mkAppM ``Eq.mpr #[ldecl.toExpr, hb]))
              pure (some (mkNot b, nb))
            else if ty2.isAppOfArity ``Not 1 && ty2.appArg! == b then
              let na ← withLocalDeclD `ha a fun ha => do
                mkLambdaFVars #[ha] (mkApp ldecl2.toExpr (← mkAppM ``Eq.mp #[ldecl.toExpr, ha]))
              pure (some (mkNot a, na))
            else pure none
          catch _ => pure none
          if let some (fty, pf) := pf? then
            -- Normalize like the M6 pass will, so the presence check matches the *asserted*
            -- forms (the raw form re-asserts every recursion — the recurring loop).
            let mut fty := fty
            let mut pf := pf
            if let some (nctx', nprocs') := p.norm? then
              let (pf', fty') ← normFactSafe nctx' nprocs' pf fty
              pf := pf'; fty := fty'
            if fty.isConstOf ``True then continue
            unless tys.contains fty || (out.map (·.1)).contains fty do
              out := out.push (fty, pf)
      pure out
    if props.size > 0 then
      trace[Egrind] "asserting {props.size} prop-equality propagation fact(s)"
      let mut goal := goal
      for (fty, pf) in props do
        goal ← goal.assert `hpe fty pf
        let (_, g) ← goal.intro1P
        goal := g
      egrindCore goal p splits resolved
      return
  -- 2a-pre. **Eager constructor-equality injection** (grind's assertInjEqs): a hypothesis
  -- `C a… = C b…` (same constructor) decomposes into component equalities via the ctor's
  -- `injEq` — `[a+c] = [5-c]` must reach cutsat as `a+c = 5-c`, and the integer solvers
  -- only read the local context. New-fact gating terminates.
  do
    let inj? ← goal.withContext do
      let env ← getEnv
      let mut tys : Array Expr := #[]
      for ldecl in ← getLCtx do
        unless ldecl.isImplementationDetail do
          tys := tys.push (← instantiateMVars ldecl.type)
      let mut out : Array (Expr × Expr × Expr) := #[]
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        if resolved.contains ldecl.toExpr then continue
        let ty ← instantiateMVars ldecl.type
        let some (_, l, r) := ty.eq? | continue
        -- Unfold reducible `Nat` endpoints (`succ x := x + 1`) without expanding
        -- structure-valued endpoints such as `Fin`, whose proof fields make injection facts
        -- unstable under normalization.
        let endpointTy ← whnf (← inferType l)
        let unfoldEndpoints :=
          endpointTy.isConstOf ``Nat && !arithHead l && !arithHead r
        let l ← if unfoldEndpoints then whnf l else pure l
        let r ← if unfoldEndpoints then whnf r else pure r
        let .const lc _ := l.getAppFn | continue
        let .const rc _ := r.getAppFn | continue
        unless lc == rc do continue
        let some (.ctorInfo ci) := env.find? lc | continue
        unless l.getAppNumArgs == ci.numParams + ci.numFields && ci.numFields > 0 do continue
        let injEqName := lc ++ `injEq
        unless env.contains injEqName do continue
        let comps? ← try
          let ie ← mkConstWithFreshMVarLevels injEqName
          let (mvs, _, ieBody) ← forallMetaTelescope (← inferType ie)
          match ieBody.eq? with
          | none => pure none
          | some (_, outerL, _) =>
          if !(← isDefEq outerL ty) then pure none else do
          let mut conjPf ← mkAppM ``Eq.mp #[← instantiateMVars (mkAppN ie mvs), ldecl.toExpr]
          let mut conjTy ← instantiateMVars (← inferType conjPf)
          let mut comps : Array (Expr × Expr) := #[]
          for _ in [0:16] do
            if conjTy.isAppOfArity ``And 2 then
              comps := comps.push (conjTy.appFn!.appArg!, ← mkAppM ``And.left #[conjPf])
              conjPf ← mkAppM ``And.right #[conjPf]
              conjTy := conjTy.appArg!
            else
              comps := comps.push (conjTy, conjPf)
              break
          pure (some comps)
        catch _ => pure none
        let some comps := comps? | continue
        for (cty, cpf) in comps do
          unless cty.eq?.isSome do continue
          -- Normalize like the M6 pass will, so the presence check matches the *asserted*
          -- forms (the raw form re-asserts every recursion — a loop).
          let mut cty := cty
          let mut cpf := cpf
          if let some (nctx', nprocs') := p.norm? then
            let (cpf', cty') ← normFactSafe nctx' nprocs' cpf cty
            cpf := cpf'; cty := cty'
          if cty.isConstOf ``True then continue
          if !tys.contains cty && !(out.map (·.1)).contains cty then
            out := out.push (cty, cpf, ldecl.toExpr)
      pure out
    if inj?.size > 0 then
      trace[Egrind] "asserting {inj?.size} constructor-injection fact(s)"
      let mut goal := goal
      let mut resolved := resolved
      for (ty, pf, source) in inj? do
        goal ← goal.assert `hinj ty pf
        let (_, g) ← goal.intro1P
        goal := g
        unless resolved.contains source do resolved := resolved.push source
      egrindCore goal p splits resolved
      return
  -- 2. destructure a `∧`/`∃`/`↔`/eager-inductive hypothesis (non-branching `cases`; a
  -- 0-constructor hypothesis — `False`, `Empty` — closes the goal here with no subgoals).
  if let some fvarId ← findDestructHyp goal then
    trace[Egrind] "destructuring a hypothesis"
    let subs ← goal.cases fvarId
    for s in subs do
      egrindCore s.mvarId p splits resolved
    return
  -- 2a′ (M9). **Nat→Int bridge**: every `Nat` arithmetic fact (`≤`/`<`/`=`/`≠`, no truncated
  -- `-`/`/`/`%`) is mirrored as its `Int` image (`Int.ofNat_le`/`ofNat_lt`/`congrArg`/ctor
  -- injectivity), normalized by grind's pipeline into linear `Int` form — the shape cutsat/
  -- linarith/Order consume. This is grind's `toInt` route: `Nat` bounds reasoning happens in
  -- `Int`, where the integer solvers live. Only genuinely new images are asserted (the
  -- recursion re-derives, finds them present, and moves on — terminating).
  if let some (nctx, nprocs) := p.norm? then
    let images ← goal.withContext do
      let natTy := mkConst ``Nat
      let hasBad (e : Expr) : Bool :=   -- truncated `Nat` subtraction: the homomorphism
        Option.isSome <| e.find? (·.isAppOf ``HSub.hSub)   -- doesn't lift it (`/`/`%` do lift)
      let mkIff (lem : Name) (pf : Expr) (ty : Expr) : MetaM (Option Expr) := do
        let iff ← mkConstWithFreshMVarLevels lem
        let (args, _, iffTy) ← forallMetaTelescope (← inferType iff)
        let some (_, rhs) := iffTy.iff? | return none
        unless ← isDefEq rhs ty do return none
        try pure (some (← mkAppM ``Iff.mpr #[← instantiateMVars (mkAppN iff args), pf]))
        catch _ => pure none
      let mut tys : Array Expr := #[]
      let mut cands : Array (Expr × Expr) := #[]   -- (imageTy-un-normalized proof, its type)
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        tys := tys.push ty
        let pf := ldecl.toExpr
        let sides? : Option (Expr × Expr × Nat) := match ty.getAppFnArgs with
          | (``LE.le, #[t, _, a, b]) => if t == natTy then some (a, b, 0) else none
          | (``LT.lt, #[t, _, a, b]) => if t == natTy then some (a, b, 1) else none
          | (``Eq, #[t, a, b]) => if t == natTy then some (a, b, 2) else none
          | (``Ne, #[t, a, b]) => if t == natTy then some (a, b, 3) else none
          | (``Not, #[q]) => match q.getAppFnArgs with   -- `by_contra` leaves `Not (a = b)`
            | (``Eq, #[t, a, b]) => if t == natTy then some (a, b, 3) else none
            | _ => none
          | _ => none
        let some (a, b, k) := sides? | continue
        if hasBad a || hasBad b then continue
        let img? ← match k with
          | 0 => mkIff ``Int.ofNat_le pf ty
          | 1 => mkIff ``Int.ofNat_lt pf ty
          | 2 => try pure (some (← mkAppM ``congrArg #[mkConst ``Int.ofNat, pf]))
                 catch _ => pure none
          | _ => (do   -- `a ≠ b` lifts via constructor injectivity; ascribe `¬(…)` so the
              -- disequality machinery recognizes it (a bare `… → False` arrow is invisible).
              let eqI ← mkEq (mkApp (mkConst ``Int.ofNat) a) (mkApp (mkConst ``Int.ofNat) b)
              let lam ← withLocalDeclD `h eqI fun h => do
                mkLambdaFVars #[h] (mkApp pf (← mkAppM ``Int.ofNat.inj #[h]))
              try pure (some (← mkExpectedTypeHint lam (mkNot eqI))) catch _ => pure none)
        let some img := img? | continue
        cands := cands.push (img, ← inferType img)
      -- Normalize each image now (the order-shape exemption would skip `≤` images later) and
      -- keep only new facts.
      let mut fresh : Array (Expr × Expr) := #[]
      for (img, ity) in cands do
        let (r, _) ← Meta.simp ity nctx nprocs
        let (img, ity) ← do
          if r.expr != ity then
            match r.proof? with
            | some rp => pure (← mkAppM ``Eq.mp #[rp, img], r.expr)
            -- definitional rewrite: the type still moved (see `normFactSafe`)
            | none => pure (← mkExpectedTypeHint img r.expr, r.expr)
          else pure (img, ity)
        if r.expr.isConstOf ``True then continue
        unless tys.contains ity || (fresh.map (·.2)).contains ity do
          fresh := fresh.push (img, ity)
      pure fresh
    if images.size > 0 then
      trace[Egrind] "asserting {images.size} Nat→Int image fact(s)"
      let mut goal := goal
      for (img, ity) in images do
        goal ← goal.assert `hint ity img
        let (_, g) ← goal.intro1P
        goal := g
      egrindCore goal p splits resolved
      return
  -- 2a‴ (M12). **Fixed-width → Nat/Int bridge**: `Fin`/`UIntN`/`USize`/`BitVec`/`IntN`
  -- facts mirror through their integer projection (`le_iff_toNat_le`-family iffs; the inj
  -- iff carries `=`/`≠`), the site block below constrains the images, and the div/mod +
  -- Nat→Int machinery finishes in the integer solvers. New-fact gating terminates.
  if let some (nctx2, nprocs2) := p.norm? then
    let uimages ← goal.withContext do
      let mkIff2 (lem : Name) (pf : Expr) (ty : Expr) : MetaM (Option Expr) := do
        let iff ← mkConstWithFreshMVarLevels lem
        let (args, _, iffTy) ← forallMetaTelescope (← inferType iff)
        let some (lhs, _) := iffTy.iff? | return none
        unless ← isDefEq lhs ty do return none
        try pure (some (← mkAppM ``Iff.mp #[← instantiateMVars (mkAppN iff args), pf]))
        catch _ => pure none
      let mut tys : Array Expr := #[]
      let mut cands : Array Expr := #[]
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        tys := tys.push ty
        let pf := ldecl.toExpr
        let sideTy? : Option (Expr × Nat) := match ty.getAppFnArgs with
          | (``LE.le, #[t, _, _, _]) => some (t, 0)
          | (``LT.lt, #[t, _, _, _]) => some (t, 1)
          | (``Eq, #[t, _, _]) => some (t, 2)
          | (``Ne, #[t, _, _]) => some (t, 3)
          | (``Not, #[q]) => match q.getAppFnArgs with
            | (``Eq, #[t, _, _]) => some (t, 3)
            -- negated comparisons (`by_contra` on an ord goal): no fixed-width type has a
            -- `not_le` norm lemma, so the `¬` survives to here — mirror it by contraposition
            | (``LE.le, #[t, _, _, _]) => some (t, 4)
            | (``LT.lt, #[t, _, _, _]) => some (t, 5)
            | _ => none
          | _ => none
        let some (t, k) := sideTy? | continue
        -- `UIntN`/`USize`/`IntN` are constants; `BitVec n`/`Fin n` are applications — all
        -- bridge through their integer projection (toNat / toInt / val). Entries carry the
        -- concrete lemma names: (le-iff, lt-iff, projection, inj-iff).
        let info? : Option (Name × Name × Name × Name) := match t with
          | .const tn _ =>
            if [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize].contains tn then
              some (tn ++ `le_iff_toNat_le, tn ++ `lt_iff_toNat_lt, tn ++ `toNat, tn ++ `toNat_inj)
            else if [``Int8, ``Int16, ``Int32, ``Int64, ``ISize].contains tn then
              some (tn ++ `le_iff_toInt_le, tn ++ `lt_iff_toInt_lt, tn ++ `toInt, tn ++ `toInt_inj)
            else none
          | _ =>
            if t.isAppOf ``BitVec then
              some (``BitVec.le_def, ``BitVec.lt_def, ``BitVec.toNat, ``BitVec.toNat_inj)
            else if t.isAppOf ``Fin then
              some (``Fin.le_def, ``Fin.lt_def, ``Fin.val, ``Fin.val_inj)
            else none
        let some (leLem, ltLem, projC, injLem) := info? | continue
        let img? ← match k with
          | 0 => mkIff2 leLem pf ty
          | 1 => mkIff2 ltLem pf ty
          | 2 => try
                  -- eta-expand the projection (`Fin.val`'s implicit `{n}` defeats a bare
                  -- const as `congrArg`'s function argument), then hint the beta-reduced
                  -- type — a `(fun x => x.toNat) a` redex would fork the atom identity
                  let projFn ← withLocalDeclD `x t fun x => do
                    mkLambdaFVars #[x] (← mkAppM projC #[x])
                  let pf' ← mkAppM ``congrArg #[projFn, pf]
                  let some (_, a, b) := ty.eq? | throwError "egrind: not an eq"
                  let hinted ← mkEq (← mkAppM projC #[a]) (← mkAppM projC #[b])
                  pure (some (← mkExpectedTypeHint pf' hinted))
                 catch _ => pure none
          | 4 | 5 => (do   -- `¬(a ≤ b)` / `¬(a < b)`: contrapose through the iff's `.mpr`
              try
                let iff ← mkConstWithFreshMVarLevels (if k == 4 then leLem else ltLem)
                let (iargs, _, iffTy) ← forallMetaTelescope (← inferType iff)
                let some (lhsI, rhsI) := iffTy.iff? | throwError "egrind: not an iff"
                unless ← isDefEq lhsI ty.appArg! do throwError "egrind: no unify"
                let iffI ← instantiateMVars (mkAppN iff iargs)
                let rhsI ← instantiateMVars rhsI
                let lam ← withLocalDeclD `h rhsI fun h => do
                  mkLambdaFVars #[h] (mkApp pf (← mkAppM ``Iff.mpr #[iffI, h]))
                pure (some (← mkExpectedTypeHint lam (mkNot rhsI)))
              catch _ => pure none)
          | _ => (do   -- `a ≠ b` (or `by_contra`'s `Not (a = b)`) via `toNat_inj.mp`
              let ab? : Option (Expr × Expr) := match ty.getAppFnArgs with
                | (``Ne, #[_, a, b]) => some (a, b)
                | (``Not, #[q]) => match q.getAppFnArgs with
                  | (``Eq, #[_, a, b]) => some (a, b)
                  | _ => none
                | _ => none
              match ab? with
              | some (a, b) =>
                try
                  let eqN ← mkEq (← mkAppM projC #[a]) (← mkAppM projC #[b])
                  let lam ← withLocalDeclD `h eqN fun h => do
                    let inj ← mkConstWithFreshMVarLevels injLem
                    let (iargs, _, iTy) ← forallMetaTelescope (← inferType inj)
                    let some (lhsI, _) := iTy.iff? | throwError "egrind: no iff"
                    unless ← isDefEq lhsI eqN do throwError "egrind: no unify"
                    let ab ← mkAppM ``Iff.mp #[← instantiateMVars (mkAppN inj iargs), h]
                    mkLambdaFVars #[h] (mkApp pf ab)
                  pure (some (← mkExpectedTypeHint lam (mkNot eqN)))
                catch _ => pure none
              | none => pure none)
        let some img := img? | continue
        cands := cands.push img
      let mut fresh : Array (Expr × Expr) := #[]
      for img in cands do
        let ity ← inferType img
        let (r, _) ← Meta.simp ity nctx2 nprocs2
        let (img, ity) ← do
          if r.expr != ity then
            match r.proof? with
            | some rp => pure (← mkAppM ``Eq.mp #[rp, img], r.expr)
            -- definitional rewrite: the type still moved (see `normFactSafe`)
            | none => pure (← mkExpectedTypeHint img r.expr, r.expr)
          else pure (img, ity)
        if r.expr.isConstOf ``True then continue
        unless tys.contains ity || (fresh.map (·.2)).contains ity do
          fresh := fresh.push (img, ity)
      pure fresh
    -- **Site facts**, same round (one assert batch, one recursion): every fixed-width-typed
    -- site — lctx variables and app subterms — contributes its integer image facts: the
    -- representation bound (`Fin.is_lt`, `toNat_lt`, `BitVec.isLt`; signed types get
    -- min/max), the operation homomorphism (`Fin.val_add`, `toNat_mul`, …: images land in
    -- `… % size` form, which the div/mod omega encoding then constrains), the `OfNat`
    -- literal image (`val_ofNat`) for symbolic sizes, and the ground value of closed sites
    -- (whnf-evaluated, by `rfl`) — grind's ToInt bridge as seeded facts.
    let nctx3 := nctx2
    let nprocs3 := nprocs2
    let fw ← goal.withContext do
      -- kind: 0 = Fin, 1 = unsigned toNat, 2 = BitVec, 3 = signed toInt
      let classify (t : Expr) : Option (Nat × Name) := match t with
        | .const tn _ =>
          if [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize].contains tn then some (1, tn)
          else if [``Int8, ``Int16, ``Int32, ``Int64, ``ISize].contains tn then some (3, tn)
          else none
        | _ =>
          if t.isAppOf ``BitVec then some (2, ``BitVec)
          else if t.isAppOf ``Fin then some (0, ``Fin)
          else none
      let ops : List (Name × String) :=
        [(``HAdd.hAdd, "add"), (``HMul.hMul, "mul"), (``HSub.hSub, "sub"),
         (``HDiv.hDiv, "div"), (``HMod.hMod, "mod")]
      let mut tys : Array Expr := #[]
      let mut fresh : Array (Expr × Expr) := #[]
      let mut seenSites : Std.HashSet Expr := {}
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        tys := tys.push (← instantiateMVars ldecl.type)
      let lctx ← getLCtx
      -- candidate sites: fixed-width lctx variables (bounds for the atoms — `collectSubterms`
      -- only yields apps) plus every app subterm of the hypothesis types
      let mut cands3 : Array Expr := #[]
      for ldecl in lctx do
        unless ldecl.isImplementationDetail do
          if (classify (← instantiateMVars ldecl.type)).isSome then
            cands3 := cands3.push ldecl.toExpr
      cands3 := cands3 ++ collectSubterms tys
      -- **Activation gate**: the bridge fires only on fixed-width *arithmetic* — a mirrored
      -- comparison (`uimages`) or an op site. A bare literal/variable of a fixed-width type
      -- (a `(0 : Fin (n+1))` inside a Nat goal) must not seed: its facts crowd egg's budgets
      -- on goals the plain path already closes (the canon_ofnat regression class).
      let hasOp := cands3.any fun sub =>
        if ops.any (fun (op, _) => sub.isAppOfArity op 6) then
          (classify sub.getAppArgs[2]!).isSome
        else if sub.isAppOfArity ``Neg.neg 3 then
          (classify sub.getAppArgs[0]!).isSome
        else false
      unless !uimages.isEmpty || hasOp do return #[]
      for sub in cands3 do
          if seenSites.contains sub then continue
          seenSites := seenSites.insert sub
          -- the site's fixed-width type, computed without `inferType`: fvar decls carry it,
          -- op/literal heads carry it as a type argument
          let t? : Option Expr :=
            if sub.isFVar then (lctx.find? sub.fvarId!).map (·.type)
            else if ops.any (fun (op, _) => sub.isAppOfArity op 6) then
              some sub.getAppArgs[2]!
            else if sub.isAppOfArity ``Neg.neg 3 || sub.isAppOfArity ``OfNat.ofNat 3 then
              some sub.getAppArgs[0]!
            else if sub.isAppOfArity ``BitVec.ofNat 2 then
              some (mkApp (mkConst ``BitVec) sub.getAppArgs[0]!)
            else none
          let some t := t? | continue
          let some (kind, ns) := classify t | continue
          if let some ref := p.seeded? then
            if (← ref.get).contains sub then continue
            ref.modify (·.insert sub)
          let pfxStr : String := if kind == 0 then "val" else "toNat"
          let projC : Name := if kind == 0 then ``Fin.val
            else if kind == 3 then ns ++ `toInt else ns ++ `toNat
          let mut pfs : Array Expr := #[]
          -- representation bound(s)
          let boundPfs ← try
            match kind with
            | 0 => pure #[← mkAppM ``Fin.is_lt #[sub]]
            | 1 => pure #[← mkAppM (ns ++ `toNat_lt) #[sub]]
            | 2 => pure #[← mkAppM ``BitVec.isLt #[sub]]
            | _ => pure #[← mkAppM (ns ++ `minValue_le_toInt) #[sub],
                          ← mkAppM (ns ++ `toInt_le) #[sub]]
          catch _ => pure #[]
          pfs := pfs ++ boundPfs
          -- operation homomorphism (signed homs are `bmod`-shaped — no Int encoding yet)
          if kind != 3 then
            for (op, sfx) in ops do
              if sub.isAppOfArity op 6 then
                let a := sub.getAppArgs[4]!
                let b := sub.getAppArgs[5]!
                if let some pf ← try
                    pure (some (← mkAppM (Name.str ns s!"{pfxStr}_{sfx}") #[a, b]))
                  catch _ => pure none then
                  pfs := pfs.push pf
            if sub.isAppOfArity ``Neg.neg 3 then
              if let some pf ← try
                  pure (some (← mkAppM (Name.str ns s!"{pfxStr}_neg") #[sub.getAppArgs[2]!]))
                catch _ => pure none then
                pfs := pfs.push pf
            -- `OfNat` image with a *symbolic* size (`(0 : Fin (p+1))`, `(1 : BitVec w)`):
            -- `val_ofNat`/`toNat_ofNat` on the `Fin.ofNat`/`BitVec.ofNat` spelling, retyped
            -- onto the literal's `OfNat` spelling (defeq via the instance)
            if sub.isAppOfArity ``OfNat.ofNat 3 && (kind == 0 || kind == 2) && t.hasFVar then
              let kLit := sub.getAppArgs[1]!
              if let some pf ← try
                  let n := t.appArg!
                  let lem ← match kind with
                    | 0 => mkAppM ``Fin.val_ofNat #[n, kLit]
                    | _ => mkAppM ``BitVec.toNat_ofNat #[kLit, n]
                  let some (_, _, rhs) := (← inferType lem).eq?
                    | throwError "egrind: not an eq"
                  let projSub ← mkAppM projC #[sub]
                  pure (some (← mkExpectedTypeHint lem (← mkEq projSub rhs)))
                catch _ => pure none then
                pfs := pfs.push pf
            -- ground value of a closed site: the projection whnf-evaluates to a literal
            if !sub.hasFVar && !sub.hasMVar then
              if let some pf ← try
                  let img ← mkAppM projC #[sub]
                  let w ← whnf img
                  if w.isRawNatLit && w != img then
                    pure (some (← mkExpectedTypeHint (← mkEqRefl img) (← mkEq img w)))
                  else pure none
                catch _ => pure none then
                pfs := pfs.push pf
          for pf0 in pfs do
            let mut pf := pf0
            let mut fty ← inferType pf
            -- Normalize like the M6 pass will (folds `2 ^ 8` → `256`, `Nat.zero_mod`, …) so
            -- the presence check matches the asserted forms — the recurring-loop discipline.
            let (pf', fty') ← normFactSafe nctx3 nprocs3 pf fty
            pf := pf'; fty := fty'
            if fty.isConstOf ``True then continue
            let wasResolved ← resolved.anyM fun old =>
              tryCatchRuntimeEx (isDefEq old fty) (fun _ => pure false)
            if wasResolved then continue
            unless tys.contains fty || (fresh.map (·.2)).contains fty
                || (uimages.map (·.2)).contains fty do
              fresh := fresh.push (pf, fty)
      pure fresh
    let fwAll := uimages ++ fw
    if fwAll.size > 0 then
      trace[Egrind] "asserting {fwAll.size} fixed-width bridge fact(s): {fwAll.map (·.2)}"
      let mut goal := goal
      for (pf, fty) in fwAll do
        goal ← goal.assert `hfw fty pf
        let (_, g) ← goal.intro1P
        goal := g
      egrindCore goal p splits resolved
      return
  -- 2a″ (M9). **Div/mod elimination**: every `Int`-typed `t % k` / `t / k` with a positive
  -- literal divisor in a hypothesis gets its defining constraints asserted —
  -- `t % k + k * (t / k) = t`, `0 ≤ t % k`, `t % k < k` — the omega encoding. The integer
  -- solvers then treat `%`/`/` as constrained atoms (grind's cutsat internalizes them the
  -- same way). New-fact gating terminates the recursion as usual.
  do
    let dm ← goal.withContext do
      let posLit? (e : Expr) : Option Nat := match e.getAppFnArgs with
        | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit?.bind fun n => if n > 0 then some n else none
        | _ => none
      let mut tys : Array Expr := #[]
      let mut sites : Array (Expr × Expr) := #[]   -- (t, k) with k a positive literal
      let mut seenSites : Std.HashSet Expr := {}
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        tys := tys.push ty
        for sub in collectSubterms #[ty] do
          let args := sub.getAppArgs
          if (sub.isAppOfArity ``HMod.hMod 6 || sub.isAppOfArity ``HDiv.hDiv 6) &&
              !seenSites.contains sub then
            seenSites := seenSites.insert sub
            if let some ref := p.seeded? then
              if (← ref.get).contains sub then continue
              ref.modify (·.insert sub)
            let t := args[4]!
            let k := args[5]!
            if (← inferType t).isConstOf ``Int && (posLit? k).isSome then
              sites := sites.push (t, k)
      let mut fresh : Array (Expr × Expr) := #[]
      for (t, k) in sites do
        let facts? ← try
          let pf1 ← mkAppM ``Int.emod_add_ediv #[t, k]
          let hkNe ← mkDecideProof (← mkAppM ``Ne #[k, mkIntLit 0])
          let pf2 ← mkAppM ``Int.emod_nonneg #[t, hkNe]
          let hkPos ← mkDecideProof (← mkAppM ``LT.lt #[mkIntLit 0, k])
          let pf3 ← mkAppM ``Int.emod_lt_of_pos #[t, hkPos]
          pure (some #[pf1, pf2, pf3])
        catch _ => pure none
        let some facts := facts? | continue
        for pf0 in facts do
          let mut pf := pf0
          let mut fty ← inferType pf
          -- Normalize like the M6 pass will, so the presence check matches the *asserted*
          -- (normalized) forms — a raw-form check would re-assert every recursion, looping.
          if let some (nctx', nprocs') := p.norm? then
            unless fty.isAppOfArity ``LE.le 4 || fty.isAppOfArity ``LT.lt 4 do
              let (pf', fty') ← normFactSafe nctx' nprocs' pf fty
              pf := pf'; fty := fty'
          if fty.isConstOf ``True then continue
          unless tys.contains fty || (fresh.map (·.2)).contains fty do
            fresh := fresh.push (pf, fty)
      pure fresh
    if dm.size > 0 then
      trace[Egrind] "asserting {dm.size} div/mod defining fact(s): {dm.map (·.2)}"
      let mut goal := goal
      for (pf, fty) in dm do
        goal ← goal.assert `hdm fty pf
        let (_, g) ← goal.intro1P
        goal := g
      egrindCore goal p splits resolved
      return
  -- 2a⁗′ (M16). **sizeOf defining facts**: every `sizeOf` site contributes its defining
  -- equation as a hypothesis — a `ctor.sizeOf_spec` instance for a constructor argument, an
  -- rfl-unfolding (`sizeOf (a : Nat) = a`) when whnf reduces to an atom or literal — so the
  -- integer solvers see through `sizeOf` without an egg round-trip (egg-side spec rules can
  -- prove the equalities in-graph, but the sum form is never an extraction representative,
  -- so the forward exchange cannot surface them). New-fact gating terminates the recursion:
  -- a spec's RHS introduces component `sizeOf` sites, each seeded one recursion later.
  do
    let sz ← goal.withContext do
      let mut tys : Array Expr := #[]
      let mut fresh : Array (Expr × Expr) := #[]
      let mut seenSites : Std.HashSet Expr := {}
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        tys := tys.push (← instantiateMVars ldecl.type)
      let env ← getEnv
      for ty in tys do
        for sub in collectSubterms #[ty] do
          if sub.isAppOfArity ``SizeOf.sizeOf 3 && !seenSites.contains sub then
            seenSites := seenSites.insert sub
            if let some ref := p.seeded? then
              if (← ref.get).contains sub then continue
              ref.modify (·.insert sub)
            let arg := sub.getAppArgs[2]!
            let pf? ← try
              let ctorSpec? : Option Name := do
                let .const cn _ := arg.getAppFn | none
                let .ctorInfo _ ← env.find? cn | none
                let specName := cn ++ `sizeOf_spec
                if env.contains specName then some specName else none
              match ctorSpec? with
              | some specName =>
                let lem ← mkConstWithFreshMVarLevels specName
                let (mvars, _, body) ← forallMetaTelescope (← inferType lem)
                match body.eq? with
                | some (_, l, _) =>
                  if ← isDefEq l sub then
                    pure (some (← instantiateMVars (mkAppN lem mvars)))
                  else pure none
                | none => pure none
              | none =>
                let w ← whnf sub
                if (w.isFVar || w.isRawNatLit) && w != sub then
                  pure (some (← mkExpectedTypeHint (← mkEqRefl sub) (← mkEq sub w)))
                else pure none
            catch _ => pure none
            if let some pf := pf? then
              let mut pf := pf
              let mut fty ← inferType pf
              -- Normalize like the M6 pass will, so the presence check matches the *asserted*
              -- forms (an un-normalized check re-asserts every recursion — a loop).
              if let some (nctx', nprocs') := p.norm? then
                let (pf', fty') ← normFactSafe nctx' nprocs' pf fty
                pf := pf'; fty := fty'
              if fty.isConstOf ``True then continue
              unless tys.contains fty || (fresh.map (·.2)).contains fty do
                fresh := fresh.push (pf, fty)
      pure fresh
    if sz.size > 0 then
      trace[Egrind] "asserting {sz.size} sizeOf defining fact(s): {sz.map (·.2)}"
      let mut goal := goal
      for (pf, fty) in sz do
        goal ← goal.assert `hsz fty pf
        let (_, g) ← goal.intro1P
        goal := g
      egrindCore goal p splits resolved
      return
  -- 2a⁗″ (M16). **Nat-sub / natAbs / toNat defining facts** (omega's encodings): each site
  -- seeds its linear identity + case split as hypotheses, so cutsat and the splitter decide
  -- truncated subtraction and the Int↔Nat coercion functions. New-fact gating terminates.
  do
    let sz ← goal.withContext do
      let mut tys : Array Expr := #[]
      let mut fresh : Array (Expr × Expr) := #[]
      let mut seenSites : Std.HashSet Expr := {}
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        tys := tys.push (← instantiateMVars ldecl.type)
      for ty in tys do
        for sub in collectSubterms #[ty] do
          if seenSites.contains sub then continue
          seenSites := seenSites.insert sub
          unless sub.isAppOfArity ``HSub.hSub 6 || sub.isAppOfArity ``Int.natAbs 1
              || sub.isAppOfArity ``Int.toNat 1 do continue
          if let some ref := p.seeded? then
            if (← ref.get).contains sub then continue
            ref.modify (·.insert sub)
          let pfs? ← try
            if sub.isAppOfArity ``HSub.hSub 6 then
              let a := sub.getAppArgs[4]!
              let b := sub.getAppArgs[5]!
              if (← inferType a).isConstOf ``Nat then
                pure (some #[← mkAppM ``Egrind.sub_ident #[a, b],
                             ← mkAppM ``Egrind.sub_total #[a, b]])
              else pure none
            else if (sub.isAppOfArity ``HMod.hMod 6 || sub.isAppOfArity ``HDiv.hDiv 6) then
              -- Nat `%`/`/` sites (the existing div/mod block is Int-only): the Euclidean
              -- identity + the mod upper bound, omega's Nat encoding.
              let a := sub.getAppArgs[4]!
              let k := sub.getAppArgs[5]!
              if (← inferType a).isConstOf ``Nat then
                let mut pfs : Array Expr := #[← mkAppM ``Nat.div_add_mod #[a, k]]
                let hkPos? ← try
                  let pf ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, k])
                  Meta.check pf
                  pure (some pf)
                catch _ => pure none
                if let some hk := hkPos? then
                  pfs := pfs.push (← mkAppM ``Nat.mod_lt #[a, hk])
                pure (some pfs)
              else pure none
            else if sub.isAppOfArity ``Int.natAbs 1 then
              let a := sub.appArg!
              pure (some #[← mkAppM ``Int.natAbs_eq #[a],
                           ← mkAppM ``Int.natCast_nonneg #[sub]])
            else if sub.isAppOfArity ``Int.toNat 1 then
              let a := sub.appArg!
              pure (some #[← mkAppM ``Int.self_le_toNat #[a],
                           ← mkAppM ``Egrind.toNat_cases #[a],
                           ← mkAppM ``Int.natCast_nonneg #[sub]])
            else pure none
          catch _ => pure none
          let some pfs := pfs? | continue
          for pf0 in pfs do
            let mut pf := pf0
            let mut fty ← inferType pf
            if let some (nctx', nprocs') := p.norm? then
              unless fty.isAppOfArity ``LE.le 4 || fty.isAppOfArity ``Or 2 do
                let (pf', fty') ← normFactSafe nctx' nprocs' pf fty
                pf := pf'; fty := fty'
            if fty.isConstOf ``True then continue
            if resolved.contains fty then continue
            -- A disjunction one of whose disjuncts is already a hypothesis is DECIDED (we
            -- are inside its split branch) — re-asserting it would re-split forever. Defeq
            -- comparison: normalization respells the branch hypothesis.
            if fty.isAppOfArity ``Or 2 then
              let d1 := fty.appFn!.appArg!
              let d2 := fty.appArg!
              -- Full-transparency defeq (Simp.Arith-respelled branch hypotheses are only
              -- *definitionally* equal to the disjunct at default transparency), but
              -- runtime-safe: on structure-wrapped fixed-width arithmetic the unfolding
              -- (`UInt8.toNat (c - a - b)` → symbolic `Nat.modCore` WF recursion) blows
              -- `maxRecDepth` — degrade that pair to "not decided", never a dead goal.
              let decided ← tys.anyM fun t => do
                if t.isAppOfArity ``Or 2 then pure false
                else
                  let chk d := tryCatchRuntimeEx (isDefEq t d) (fun _ => pure false)
                  chk d1 <||> chk d2
              if decided then continue
            unless tys.contains fty || (fresh.map (·.2)).contains fty do
              fresh := fresh.push (pf, fty)
      pure fresh
    if sz.size > 0 then
      trace[Egrind] "asserting {sz.size} sub/natAbs/toNat defining fact(s)"
      let mut goal := goal
      for (pf, fty) in sz do
        goal ← goal.assert `hsn fty pf
        let (_, g) ← goal.intro1P
        goal := g
      egrindCore goal p splits resolved
      return
  -- 2a⁗ (M16). **HEq → Eq**: a heterogeneous-equality hypothesis whose sides' types are
  -- definitionally equal converts to a plain equality (`eq_of_heq`), joining the ground-
  -- rewrite machinery. New-fact gating terminates the recursion.
  do
    let heqs ← goal.withContext do
      let mut tys : Array Expr := #[]
      let mut out : Array (Expr × Expr) := #[]
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        tys := tys.push (← instantiateMVars ldecl.type)
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if let some (tA, a, tB, b) := ty.heq? then
          if ← isDefEq tA tB then
            let pf? ← try
              let pf ← mkAppM ``eq_of_heq #[ldecl.toExpr]
              let pty ← inferType pf
              if tys.contains pty || (out.map (·.2)).contains pty then pure none
              else pure (some (pf, pty))
            catch _ => pure none
            if let some (pf, pty) := pf? then
              out := out.push (pf, pty)
          else pure ()
      pure out
    if heqs.size > 0 then
      trace[Egrind] "converting {heqs.size} HEq hypothesis(es) to Eq"
      let mut goal := goal
      for (pf, pty) in heqs do
        goal ← goal.assert `heq pty pf
        let (_, g) ← goal.intro1P
        goal := g
      egrindCore goal p splits resolved
      return
  -- 2b. modus ponens on local implications: `h : A → B` with `ha : A` present and `B` absent
  -- asserts `h ha : B` (grind derives this by truth propagation in its e-graph; egrind's
  -- solvers and E-matcher want the fact explicit). An implication fires at most once — after
  -- firing, `B` is present — so this terminates.
  let mp? ← goal.withContext do
    let mut hyps : Array (Expr × Expr) := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      hyps := hyps.push (← instantiateMVars ldecl.type, ldecl.toExpr)
    let mut res : Option (Expr × Expr) := none
    for (ty, pf) in hyps do
      if res.isSome then break
      -- `¬P` is an implication `P → False` behind the `Not` constant — modus ponens applies
      -- (this is how a direct `P`/`¬P` contradiction surfaces as a `False` hypothesis).
      let (d, b) ← match ty with
        | .forallE _ d b _ => if b.hasLooseBVar 0 then continue else pure (d, b)
        | _ =>
          if ty.isAppOfArity ``Not 1 then pure (ty.appArg!, mkConst ``False)
          else continue
      unless (← isProp d) && (← isProp b) do continue
      if hyps.any (fun (ty2, _) => ty2 == b) then continue
      for (ty2, pf2) in hyps do
        if res.isNone && ty2 == d then
          res := some (mkApp pf pf2, b)
    pure res
  if let some (pf, pfTy) := mp? then
    trace[Egrind] "modus ponens: asserting {pfTy}"
    let goal ← goal.assert `hmp pfTy pf
    let (_, goal) ← goal.intro1P
    egrindCore goal p splits resolved
    return
  if p.en.order    then if ← attempt "Order"        (trySolveOrder goal)    then return
  if p.en.ac       then if ← attempt "AC"           (trySolveAC goal)       then return
  if p.en.ring     then if ← attempt "CommRing"     (trySolveRing goal)     then return
  if p.en.linarith then if ← attempt "linarith"     (trySolveLinarith goal) then return
  if p.en.lia then
    let pushedRef ← IO.mkRef (#[] : Array Expr)
    if ← attempt "cutsat (lia)" (trySolveCutsat goal (pushedOut? := some pushedRef)) then return
    -- Facts cutsat derived mid-solve (negative-dvd emod bounds) but could not use — feeding
    -- them mid-state misses (measured: the same system closes through the batch path).
    -- Assert as hypotheses and re-run the pipeline; new-fact gating terminates.
    let pushed ← pushedRef.get
    if !pushed.isEmpty then
      -- Runtime-safe: `inferType` on a solver-produced proof term can recurse past
      -- `maxRecDepth` (structure-wrapped arithmetic); a dead drain must degrade to "no
      -- derived facts", not kill the goal.
      let fresh ← tryCatchRuntimeEx
        (goal.withContext do
          let mut tys : Array Expr := #[]
          for ldecl in ← getLCtx do
            unless ldecl.isImplementationDetail do
              tys := tys.push (← instantiateMVars ldecl.type)
          let mut fresh : Array (Expr × Expr) := #[]
          for pf in pushed do
            let ty ← instantiateMVars (← inferType pf)
            -- Solver-generated expressions may differ only in synthesized instance terms after
            -- normalization. Structural equality misses those duplicates and recurses forever.
            let mut duplicate := false
            for known in tys do
              if ← isDefEq known ty then duplicate := true; break
            unless duplicate do
              for (_, known) in fresh do
                if ← isDefEq known ty then duplicate := true; break
            unless duplicate do
              fresh := fresh.push (pf, ty)
          pure fresh)
        (fun _ => pure #[])
      if fresh.size > 0 then
        trace[Egrind] "asserting {fresh.size} cutsat-derived fact(s)"
        let mut goal := goal
        for (pf, ty) in fresh do
          goal ← goal.assert `hcd ty pf
          let (_, g) ← goal.intro1P
          goal := g
        egrindCore goal p splits resolved
        return
  -- M8 reverse exchange: equalities a solver *derives* without closing become hypotheses, so
  -- egg's congruence closure and the other solvers can build
  -- on them (`x ≤ y, y ≤ x ⊢ f x = f y`). Only genuinely new equalities are asserted, so the
  -- recursion re-derives them, finds them present, and moves on — terminating.
  let moduleEqContext ← goal.withContext hasModuleEquality
  if p.en.order || (p.en.linarith && moduleEqContext) then
    let fresh ← goal.withContext do
      -- `tryCatchRuntimeEx`: a recursion bomb in the derived-eqs pass (a *runtime*
      -- exception plain `catch` skips) degrades to "no derived equalities".
      let mut eqs : Array (Expr × Expr × Expr) := #[]
      if p.en.order then
        eqs := eqs ++ (← tryCatchRuntimeEx (orderDerivedEqs goal) (fun _ => pure #[]))
      if p.en.linarith && moduleEqContext then
        eqs := eqs ++ (← tryCatchRuntimeEx (linarithDerivedEqs goal) (fun _ => pure #[]))
      let mut fresh : Array (Expr × Expr) := #[]
      for (a, b, pf) in eqs do
        let ty ← mkEq a b
        let mut dup := false
        for ldecl in ← getLCtx do
          if !ldecl.isImplementationDetail && (← instantiateMVars ldecl.type) == ty then
            dup := true
        unless dup do fresh := fresh.push (ty, pf)
      pure fresh
    if fresh.size > 0 then
      trace[Egrind] "asserting {fresh.size} solver-derived equality(ies)"
      -- Use a derived equality directly on the target when one of its sides occurs there.
      -- Composite terms such as `X n` cannot be eliminated by `subst`, and the CommRing
      -- driver does not rewrite its input equations through one another before refutation.
      let rewritten? ← goal.withContext do
        let target ← instantiateMVars (← goal.getType)
        let mut result : Option MVarId := none
        for (_, pf) in fresh do
          if result.isSome then break
          for symm in #[false, true] do
            if result.isSome then break
            let saved ← saveState
            let r? ← try
              let r ← goal.rewrite target pf symm
              if r.eNew == target then pure none
              else some <$> goal.replaceTargetEq r.eNew r.eqProof
            catch _ => pure none
            match r? with
            | some goal' => result := some goal'
            | none => restoreState saved
        pure result
      if let some goal' := rewritten? then
        trace[Egrind] "rewrote the target with a solver-derived equality"
        egrindCore goal' p splits resolved
        return
      let mut goal := goal
      for (ty, pf) in fresh do
        goal ← goal.assert `heqd ty pf
        let (_, g) ← goal.intro1P
        goal := g
      egrindCore goal p splits resolved
      return
  -- Congruence / equational / refutation-by-disequality goals: the egg saturation core.
  -- A general proposition saturates only after the refutation fallback has changed its goal
  -- to `False`. Saturating it directly first repeats the complete DB/matcher pass after
  -- `by_contra`; the refutation pass can derive the same proposition and contradict `¬P`.
  let saturationTarget ← goal.withContext do instantiateMVars (← goal.getType)
  -- Top-level order propositions keep the direct pass. The Order solver deliberately leaves
  -- some canonicalization goals to egg (`min`, fixed-width projections), and refutation mode
  -- loses those trigger shapes.
  let directOrder :=
    saturationTarget.isAppOfArity ``LE.le 4 || saturationTarget.isAppOfArity ``LT.lt 4 ||
    saturationTarget.isAppOfArity ``GE.ge 4 || saturationTarget.isAppOfArity ``GT.gt 4
  let runSaturation :=
    saturationTarget.eq?.isSome || saturationTarget.isConstOf ``False || directOrder
  let graphConds ← IO.mkRef (#[] : Array Expr)
  let derivedFacts ← IO.mkRef (#[] : Array (Expr × Expr))
  let derivedEqs ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let goalAliases ← IO.mkRef (#[] : Array Expr)
  let listSumGoal := (saturationTarget.find? fun e => e.isAppOf ``List.sum).isSome
  -- **Divisor value inference** (cutsat): a *variable* divisor `d` in `_ % d` / `_ / d` is opaque
  -- to cutsat (which encodes `%`/`/` only for a literal divisor). If the integer solvers prove
  -- `d = c` for a context literal `c` from `d`'s bounds, assert it; the next round substitutes
  -- `_ % d → _ % c` and closes (`grind_linearize`: `1 < b ≤ 2` pins `b = 2`, so `a % b → a % 2`).
  -- Gated on a variable divisor being present (rare), so ordinary goals never pay for it.
  let divFact? ← goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let mut space := #[target]
    let mut existing : Array Expr := #[]
    for ldecl in ← getLCtx do
      unless ldecl.isImplementationDetail do
        let ty ← instantiateMVars ldecl.type
        space := space.push ty; existing := existing.push ty
    let subs := Egrind.collectSubterms space
    let mut divisors : Array Expr := #[]
    let mut seenD : Std.HashSet Expr := {}
    for sub in subs do
      if sub.isAppOfArity ``HMod.hMod 6 || sub.isAppOfArity ``HDiv.hDiv 6 then
        let d := sub.appArg!
        if d.isFVar && !seenD.contains d then
          let dty ← instantiateMVars (← inferType d)
          if dty.isConstOf ``Int || dty.isConstOf ``Nat then
            seenD := seenD.insert d; divisors := divisors.push d
    if divisors.isEmpty then return none
    let mut lits : Array Expr := #[]
    for sub in subs do
      if sub.isAppOf ``OfNat.ofNat && !sub.hasFVar && !sub.hasExprMVar && !lits.contains sub then
        lits := lits.push sub
    let litsC := lits[0:min lits.size 8].toArray
    for d in divisors do
      -- Skip a divisor already pinned to a literal (the recursion's termination guard).
      let pinned := existing.any fun ty => match ty.eq? with
        | some (_, a, b) => (a == d && !b.hasFVar) || (b == d && !a.hasFVar)
        | none => false
      if pinned then continue
      for c in litsC do
        if !(← try isDefEq (← inferType d) (← inferType c) catch _ => pure false) then continue
        let mv ← mkFreshExprMVar (← mkEq d c)
        let proved ← tryCatchRuntimeEx
          (try (if ← trySolveCutsat mv.mvarId! then pure true else trySolveLinarith mv.mvarId!)
           catch _ => pure false)
          (fun _ => pure false)
        if proved then return some (← instantiateMVars mv, ← mkEq d c)
    return none
  if let some (pf, ty) := divFact? then
    trace[Egrind] "inferred divisor value: {ty}"
    let goal' ← goal.assert `hdiv ty pf
    let (_, goal'') ← goal'.intro1P
    egrindCore goal'' p splits resolved
    return
  -- Forward exchange is *gated* on an arithmetic goal shape: ungated it measured −1 file (the
  -- quadratic scan ran on every failing non-arith goal); the exchanges only ever help the
  -- integer solvers, which only apply here.
  let arithGoal ← goal.withContext do
    let t ← instantiateMVars (← goal.getType)
    let t := if t.isAppOfArity ``Not 1 then t.appArg! else t
    let chk : Expr → MetaM Bool := fun e => do
      let ty ← try inferType e catch _ => pure (mkConst ``Unit)
      pure (ty.isConstOf ``Nat || ty.isConstOf ``Int)
    match t.getAppFnArgs with
    | (``LE.le, #[_, _, a, _]) => chk a
    | (``LT.lt, #[_, _, a, _]) => chk a
    | (``GE.ge, #[_, _, a, _]) => chk a
    | (``GT.gt, #[_, _, a, _]) => chk a
    | (``Eq, #[_, a, _]) => chk a
    | (``Ne, #[_, a, _]) => chk a
    | (``False, _) =>
      -- Refutation mode: arithmetic may appear only in the hypotheses.
      (← getLCtx).anyM fun ldecl => do
        if ldecl.isImplementationDetail then return false
        let hty ← instantiateMVars ldecl.type
        match hty.getAppFnArgs with
        | (``LE.le, #[_, _, a, _]) => chk a
        | (``LT.lt, #[_, _, a, _]) => chk a
        | (``GE.ge, #[_, _, a, _]) => chk a
        | (``GT.gt, #[_, _, a, _]) => chk a
        | _ => return false
    | _ => pure false
  -- Runtime-safe (SAFETY.md discipline, as for the solvers): a `maxRecDepth`/heartbeat bomb
  -- inside saturation (e.g. reduction through structure-wrapped fixed-width arithmetic) must
  -- degrade to "egg couldn't close" — the pipeline then continues to the split stage.
  let saturated ← if runSaturation then
    tryCatchRuntimeEx
      -- Generation zero is the seed set, so a `(gen := n)` budget permits rounds 0 through n.
      (trySaturateClose goal (maxRounds := p.maxGen + 1) (caps := p.caps)
        (onlyLocal := p.onlyLocal) (extras := p.extras) (erased := p.erased)
        (maxInstances := p.maxInstances) (graphConds? := some graphConds)
        -- Equality goals cannot benefit from proposition exchange before refutation. Avoid
        -- materializing unrelated forward facts in large equality-saturation problems.
        (derivedFacts? := if saturationTarget.isConstOf ``False || directOrder then
          some derivedFacts else none)
        (derivedEqs? := if moduleEqContext || listSumGoal then some derivedEqs else none)
        (goalAliases? := some goalAliases)
        (acProver? := if p.en.ac then
          some (fun a b => do
            let m ← mkFreshExprMVar (← mkEq a b)
            if ← trySolveAC m.mvarId! then pure (some (← instantiateMVars m)) else pure none)
        else none)
        (decideCache := p.decideCache?))
      (fun e => do
        trace[Egrind] "the egg core died ({e.toMessageData})"; pure false)
  else pure false
  if saturated then
    trace[Egrind] "closed via the egg saturation core"; return
  -- Proposition instances learned by E-matching must cross back into Lean's local context.
  -- Egg uses them for truth propagation, but the theory solvers only inspect hypotheses.
  -- Reassert only genuinely new normalized facts; this makes the recursive exchange finite.
  do
    let fresh ← goal.withContext do
      let mut tys : Array Expr := #[]
      for ldecl in ← getLCtx do
        unless ldecl.isImplementationDetail do
          tys := tys.push (← instantiateMVars ldecl.type)
      let mut fresh : Array (Expr × Expr) := #[]
      for (ty0, pf0) in ← derivedFacts.get do
        let mut ty := ty0
        let mut pf := pf0
        if let some (nctx', nprocs') := p.norm? then
          let (pf', ty') ← normFactSafe nctx' nprocs' pf ty
          pf := pf'; ty := ty'
        if ty.isConstOf ``True || ty.hasExprMVar then continue
        unless tys.contains ty || (fresh.map (·.2)).contains ty do
          fresh := fresh.push (pf, ty)
      pure fresh
    if fresh.size > 0 then
      trace[Egrind] "asserting {fresh.size} E-match-derived proposition fact(s)"
      let mut goal := goal
      for (pf, ty) in fresh do
        goal ← goal.assert `hematch ty pf
        let (_, g) ← goal.intro1P
        goal := g
      egrindCore goal p splits resolved
      return
  -- M16 **goal-alias proving**: the goal is a bare prop egg equates with an ord-shaped
  -- arith prop (through an `↔`/`=` hypothesis). Prove the alias as its own goal with the
  -- integer solvers, assert it, and recurse — egg then closes through the alias's class.
  for a in (← goalAliases.get).extract 0 2 do
    let closed ← goal.withContext do
      let m ← mkFreshExprMVar a
      -- `tryCatchRuntimeEx`: a solver recursion/heartbeat bomb on the alias goal (a *runtime*
      -- exception plain `catch` skips) degrades to "alias not proved", not a dead goal.
      let ok ← tryCatchRuntimeEx
        (if ← trySolveCutsat m.mvarId! then pure true
         else trySolveLinarith m.mvarId!)
        (fun _ => pure false)
      if ok then pure (some (← instantiateMVars m)) else pure none
    if let some pf := closed then
      trace[Egrind] "proved goal alias via integer solvers: {a}"
      let goal ← goal.assert `hga a pf
      let (_, goal) ← goal.intro1P
      egrindCore goal p splits resolved
      return
  -- M16 forward exchange: egg-derived ground equalities become hypotheses for the solvers.
  do
    let fresh ← goal.withContext do
      let mut tys : Array Expr := #[]
      for ldecl in ← getLCtx do
        unless ldecl.isImplementationDetail do
          tys := tys.push (← instantiateMVars ldecl.type)
      let mut fresh : Array (Expr × Expr) := #[]
      for (a, b, pf) in ← derivedEqs.get do
        let mut pf := pf
        let mut ty ← mkEq a b
        -- Normalize like the M6 pass will, so the presence check matches the *asserted*
        -- (normalized) forms — a raw-form check re-asserts the same fact every recursion.
        if let some (nctx', nprocs') := p.norm? then
          let (pf', ty') ← normFactSafe nctx' nprocs' pf ty
          pf := pf'; ty := ty'
        if ty.isConstOf ``True then continue
        unless tys.contains ty || (fresh.map (·.2)).contains ty do
          fresh := fresh.push (pf, ty)
      pure fresh
    if fresh.size > 0 then
      trace[Egrind] "asserting {fresh.size} egg-derived equality(ies)"
      let mut goal := goal
      for (pf, ty) in fresh do
        goal ← goal.assert `hegg ty pf
        let (_, g) ← goal.intro1P
        goal := g
      egrindCore goal p splits resolved
      return
  let target ← goal.withContext do instantiateMVars (← goal.getType)
  -- Goal conjunctions and equivalences are proof structure, not case-split search space.
  -- Decompose them before scanning their subterms for speculative split conditions.  In
  -- particular, an `A ↔ B` goal may contain an equality in `A`; splitting that equality first
  -- commits both branches before either implication has introduced its premise.
  if target.isAppOfArity ``And 2 || target.isAppOfArity ``Iff 2 then
    trace[Egrind] "splitting a ∧/↔ goal"
    let ctor := if target.isAppOfArity ``And 2 then ``And.intro else ``Iff.intro
    let subs ← goal.applyConst ctor
    for s in subs do
      egrindCore s { p with seeded? := (← branchSeeded p) } splits resolved
    return
  -- 3. M5: grind-parity case split — collect candidates (`∨` hyps, `[grind cases]` inductives,
  -- `ite`/`dite` conditions, `match` applications, `splitImp` antecedents), select the best by
  -- grind's heuristic, and recurse under the split budget. grind's counter rule: the first
  -- branch of a non-recursive split is free; every other branch decrements.
  if splits > 0 then
    let mut cands ← goal.withContext <|
      collectSplitCandidates goal resolved p.splitIte p.splitImp p.splitIndPred p.casesExtra
    -- M11: `ite` conditions that exist only inside the e-graph (from rule instances the
    -- subterm scan cannot see) are split candidates too.
    if p.splitIte && cands.isEmpty then
      -- Only when nothing else splits, and capped: each graph-cond branch re-runs the whole
      -- pipeline, and unclosable goals otherwise explore an expensive tree (M15).
      let mut idx := cands.size
      let gcs := (← graphConds.get).extract 0 2
      unless gcs.isEmpty do trace[Egrind] "graph-derived ite conditions: {gcs}"
      for c in gcs do
        if c.isConstOf ``True || c.isConstOf ``False then continue
        if !c.hasLooseBVars && !(← goal.withContext (isDecidedCond c)) then
          if (← goal.withContext (try isProp c catch _ => pure false)) then
            cands := cands.push { kind := .em c, numCases := 2, idx }
            idx := idx + 1
    if let some c := selectSplit? cands then
      let branchBudget := fun (i : Nat) => if i == 0 && !c.isRec then splits else splits - 1
      match c.kind with
      | .hyp fvarId =>
        trace[Egrind] "case-splitting on a hypothesis ({c.numCases} case(s))"
        -- The split consumes the hypothesis; record its TYPE as resolved so a branch's
        -- re-seeding cannot re-assert the same disjunction and split it again (the
        -- assert/split loop the toNat_cases Or hit).
        let hypTy ← goal.withContext do instantiateMVars (← fvarId.getDecl).type
        let subs ← goal.cases fvarId
        for h : i in [0:subs.size] do
          -- Fresh seeded-sites ref per branch: the memo is per-*context* — a sibling branch
          -- never saw the facts the first branch's seeding asserted.
          let branchParams := { p with seeded? := (← branchSeeded p) }
          let branchParams := { branchParams with
            maxGen := if arithGoal then min p.maxGen 4 else p.maxGen }
          egrindCore subs[i].mvarId
            branchParams
            (branchBudget i) (resolved.push hypTy)
        return
      | .em cond =>
        trace[Egrind] "splitting on a condition via Classical.em: {cond}"
        let (pf, pfTy) ← goal.withContext do
          let pf ← mkAppM ``Classical.em #[cond]
          pure (pf, ← inferType pf)
        let goal ← goal.assert `hsplit pfTy pf
        let (fv, goal) ← goal.intro1P
        let subs ← goal.cases fv
        for h : i in [0:subs.size] do
          let branchParams := { p with seeded? := (← branchSeeded p) }
          let branchParams := { branchParams with
            maxGen := if arithGoal then min p.maxGen 4 else p.maxGen }
          egrindCore subs[i].mvarId
            branchParams
            (branchBudget i) resolved
        return
      | .matchApp e =>
        trace[Egrind] "splitting a match application ({c.numCases} alternative(s))"
        let subs ← Lean.Meta.Grind.casesMatch goal e
        let mut i := 0
        for s in subs do
          -- Intro the alternative's variables/equalities, then `subst` the discriminant
          -- equalities where possible: a substituted discriminant makes the branch's `match`
          -- application reduce *syntactically* (the congruence-equation premises become
          -- trivial), which also covers dependent motives.
          let (fvars, s) ← s.intros
          let mut s := s
          for fv in fvars do
            s ← try
              let ty ← s.withContext do instantiateMVars (← fv.getDecl).type
              if ty.isEq then Lean.Meta.subst s fv   -- picks the substitutable side itself
              else pure s
            catch _ => pure s
          egrindCore s { p with seeded? := (← branchSeeded p) }
            (branchBudget i) (resolved.push e)
          i := i + 1
        return
  -- 3c (M14). **Extensionality**: a function-equality goal splits pointwise (`funext`) — the
  -- `countP p = length ∘ filter p` shape; grind's `@[grind ext]` behavior for the function
  -- case. The introduced binder feeds the usual pipeline on recursion.
  if let some (t, _, _) := target.eq? then
    if (← goal.withContext do pure (← instantiateMVars t).isForall) then
      trace[Egrind] "splitting a function equality pointwise (funext)"
      let closed ← try
        let subs ← goal.applyConst ``funext
        for s in subs do
          egrindCore s { p with seeded? := (← branchSeeded p) } splits resolved
        pure true
      catch _ => pure false
      if closed then return
  -- **egg↔solver bridge for `@[grind ext]` structure equalities** (`grind_9485`). The theory
  -- solvers reify the goal's *raw* terms and cannot see the forms egg produces via `@[grind]`
  -- rewrites. For a structure equality `a = b` whose type is `@[grind ext]`-registered, reduce it to
  -- its projection components via ext, rewrite each with the goal-relevant `@[grind]` projection
  -- equations (`simp only` — `add_p` turns `(f+g+h).p` into `(f.p+g.p)+h.p`), and recurse so the
  -- solvers reify and close each component. Gated on grind-ext registration, so library structures
  -- (List/Array, matched only by Lean's `@[ext]`) never pay the cost. `solverPrepDone` bars re-entry.
  if !p.solverPrepDone then
    let isGrindExt ← goal.withContext do
      let tgt ← instantiateMVars (← goal.getType)
      let some (ty, _, _) := tgt.eq? | return false
      let .const sname _ := ty.getAppFn | return false
      let env ← getEnv
      unless isStructure env sname && !Lean.isClass env sname do return false
      let st := Lean.Meta.Grind.grindExt.getState env
      let mut found := false
      for declName in st.extThms.toList do
        if found then break
        let ok ← try
          forallTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels declName)) fun _ concl =>
            pure (match concl.eq? with
              | some (ety, _, _) => ety.getAppFn.constName? == some sname
              | none => false)
        catch _ => pure false
        if ok then found := true
      pure found
    if isGrindExt then
      let saved ← saveState
      let closed ← try
        let subs ← Lean.Elab.Tactic.Ext.applyExtTheoremAt goal
        if subs.isEmpty then throwError "egrind: ext produced no subgoals"
        let eqCtx ← goal.withContext do
          let mut syms : NameSet := {}
          for s in subs do
            syms := syms.union (Egrind.appHeads (← instantiateMVars (← s.getType)))
          let eqNames ← Egrind.gatherGrindEqLemmas syms
          let mut thms : Lean.Meta.SimpTheorems := {}
          for n in eqNames.take 48 do
            thms ← (try thms.addConst n catch _ => pure thms)
          Simp.mkContext (config := {}) (simpTheorems := #[thms])
        for s in subs do
          let (res, _) ← s.withContext do Meta.simpTarget s eqCtx {}
          match res with
          | none => pure ()   -- simp closed this component
          | some s' => egrindCore s' { p with solverPrepDone := true } splits resolved
        pure true
      catch _ => restoreState saved; pure false
      if closed then
        trace[Egrind] "closed via grind-ext + projection-equation normalization"
        return
  -- 5. Refutation fallback: negate a still-open `Prop` goal (grind's core move) and derive
  -- `False` — `¬goal` lands in the context, where the solvers/egg/E-matching can use it.
  -- Guarded on `target ≠ False` (the negated goal recursion cannot re-enter).
  if !target.isConstOf ``False then
    if ← goal.withContext do isProp target then
      trace[Egrind] "no direct closure — negating the goal (by_contra)"
      -- On failure, fall through to the *original* goal's error (stable messages; the
      -- `#guard_msgs` negative gates pin them).
      let closed ← try
        let subs ← goal.applyConst ``Classical.byContradiction
        for s in subs do
          -- Preserve the configured budget for non-arithmetic coverage. Arithmetic refutation
          -- keeps the prior effective round count; deeper egg rounds only duplicate solver work.
          egrindCore s
            { p with maxGen := if arithGoal then min p.maxGen 3 else p.maxGen }
            splits resolved
        pure true
      catch _ => pure false
      if closed then return
  goal.withContext do
    -- Report against the goal the *user* wrote — normalization/`by_contra` may have rewritten
    -- the live target into `False` or a normal form the user never saw.
    let report := p.origGoal?.getD target
    match report.eq? with
    | some (_, lhs, rhs) =>
      throwError "egrind: could not prove `{lhs} = {rhs}` (egg's e-graph left the sides in distinct e-classes)"
    | none =>
      throwError "egrind: could not close goal (not an equality, no hypothesis contradiction, no split)\n  goal: {report}"

/-- egrind's configuration is grind's own `Config` — so grind's whole config surface
(`+flag`, `-flag`, `(field := v)`) parses unchanged. The solver toggles `order`/`ac`/`ring`/
`linarith`/`lia` map onto egrind's vendored theory solvers; the split controls `splits`/
`splitIte`/`splitImp`/`splitIndPred` drive M5's split selection; the remaining grind fields are
accepted for surface parity and ignored where egrind has no counterpart. On top, egrind's own
egg runaway caps (M4): `iters`/`nodes`/`timeout`, each overriding a dimension of egg's
saturation `Runner` when positive. -/
structure Config extends Lean.Grind.Config where
  iters   : Nat := 0
  nodes   : Nat := 0
  timeout : Nat := 0

declare_config_elab elabEgrindConfig Config

/-- The `egrind` tactic, with **grind's surface grammar**: `egrind (cfg := v) +flag -flag only
[params]`. `only` suppresses the ambient `@[grind]` equational database; `[params]` accepts
grind's parameter grammar — `thm` (with an optional `=`/`←`/`→`/`cases`/… modifier, used only
to name the declaration), `! thm`, `-thm` (erase), and `#anchor` (ignored). A named definition
contributes its equation lemmas. Set `trace.Egrind` to see which path closed the goal. -/
syntax (name := egrindTac) "egrind" Lean.Parser.Tactic.optConfig (&" only")?
  (" [" withoutPosition(Lean.Parser.Tactic.grindParam,*) "]")?
  (" => " &"done")? : tactic

/-- `egrind?` accepts the same arguments as `egrind` (grind's `grind?` surface) and currently
behaves exactly like `egrind`. -/
syntax (name := egrindTraceTac) "egrind?" Lean.Parser.Tactic.optConfig (&" only")?
  (" [" withoutPosition(Lean.Parser.Tactic.grindParam,*) "]")? : tactic

/-- The head constant an `egrind [...]` parameter names: a bare ident, or the head of an
application (`foo n`). -/
partial def paramHeadIdent? (stx : Syntax) : Option Syntax :=
  if stx.isIdent then some stx
  else if stx.getKind == ``Lean.Parser.Term.app then paramHeadIdent? stx[0]
  else none

/-- Elaborate `egrind`'s bracket parameters (grind's `grindParam` grammar) into the lemmas to
add (`extras`) and the names to erase (`erased`). The grind modifiers (`=`, `←`, `cases`, …)
select *how* grind E-matches; egrind's matcher decides that from the theorem's shape, so only
the named declaration matters here. A definition contributes its equation lemmas (grind's
`grind [f]` unfolding). -/
def elabEgrindParams (params : Array Syntax) :
    TacticM (List Name × NameSet × NameSet × NameSet × Array (Expr × Expr)) := do
  let mut extras : Array Name := #[]
  let mut erased : NameSet := {}
  let mut casesExtra : NameSet := {}
  let mut explicitDefs : NameSet := {}
  let mut localFacts : Array (Expr × Expr) := #[]   -- (proof, type)
  for p in params do
    let alt := if p.getKind == ``Lean.Parser.Tactic.grindParam then p[0] else p
    match alt.getKind with
    | ``Lean.Parser.Tactic.grindErase =>
      erased := erased.insert (← realizeGlobalConstNoOverload alt[1])
    | ``Lean.Parser.Tactic.grindLemma | ``Lean.Parser.Tactic.grindLemmaMin =>
      let t := alt[alt.getNumArgs - 1]
      match paramHeadIdent? t with
      | some id =>
        let n? ← try pure (some (← realizeGlobalConstNoOverload id)) catch _ => pure none
        match n? with
        | some n =>
          match ← getConstInfo n with
          | .defnInfo _ =>
            explicitDefs := explicitDefs.insert n
            extras := extras ++ ((← getEqnsFor? n).getD #[n])
          | .inductInfo info =>
            -- `grind [I]` on an inductive adds its intro rules: the constructors become
            -- facts/rules (`Foo.one : Foo 1` seeds `Foo 1 = True`) — and it enables
            -- case-splitting on terms of that type (grind adds `I` to its cases set): an
            -- inductive *predicate* needs the `h₂` inversion (`HasType.det`), and a *data*
            -- type `C` needs its variables split (`grind [f, C]` on `f x > 1` splits `x : C`).
            extras := extras ++ info.ctors.toArray
            casesExtra := casesExtra.insert n
          | _           => extras := extras.push n
        | none =>
          -- A *local* name (`grind [h]`, `grind [s.add_comm]`): grind accepts these. A bare
          -- local hypothesis is already a fact/matcher input — skip silently; a prop-valued
          -- term on locals is asserted as an extra fact before the run.
          let fact? ← try
            withMainContext do
              let e ← Elab.Term.elabTermEnsuringType t none
              Elab.Term.synthesizeSyntheticMVarsNoPostponing
              let e ← instantiateMVars e
              if e.isFVar then pure none
              else
                let ty ← instantiateMVars (← inferType e)
                if ← Meta.isProp ty then pure (some (e, ty)) else pure none
          catch _ => pure none
          if let some f := fact? then localFacts := localFacts.push f
      | none => logWarningAt p m!"egrind: ignoring parameter (cannot extract a constant name)"
    | _ => pure ()   -- anchors (`#hex`) and anything else: no egrind counterpart
  return (extras.toList, erased, casesExtra, explicitDefs, localFacts)

/-- Shared evaluator for `egrind` and `egrind?`: elaborate the grind-surface config, map the
solver toggles, split controls, and egg caps, collect the bracket parameters, and run
`egrindCore`. -/
def evalEgrindCore (stx : Syntax) : TacticM Unit := do
  let c ← elabEgrindConfig stx[1]
  let caps : EggCaps :=
    { iters := .ofNat c.iters, nodes := .ofNat c.nodes, seconds := .ofNat c.timeout }
  let en : Enabled :=
    { order := c.order, ac := c.ac, ring := c.ring, linarith := c.linarith, lia := c.lia }
  let onlyLocal := !stx[2].isNone
  let (extras, erased, casesExtra, explicitDefs, localFacts) ←
    if stx[3].isNone then
      pure (([], {}, {}, {}, #[]) :
        List Name × NameSet × NameSet × NameSet × Array (Expr × Expr))
    else elabEgrindParams stx[3][1].getSepArgs
  -- M6: grind's normalization context, built once per call (grind builds it per goal too).
  let normCtx ← Lean.Meta.Grind.getSimpContext c.toConfig
  let normProcs ← Lean.Meta.Grind.getSimprocs
  let mut goal ← getMainGoal
  -- Local-term parameters (`egrind [s.add_comm]`) assert as hypotheses up front.
  for (pf, ty) in localFacts do
    goal ← goal.assert `hparam ty pf
    let (_, g) ← goal.intro1P
    goal := g
  let origGoal ← goal.withContext do instantiateMVars (← goal.getType)
  let p : Params := {
    caps := caps, en := en, onlyLocal := onlyLocal, extras := extras, erased := erased,
    explicitDefs := explicitDefs,
    casesExtra := casesExtra,
    splitIte := c.splitIte, splitImp := c.splitImp, splitIndPred := c.splitIndPred,
    maxGen := c.gen, maxInstances := c.instances,
    norm? := some (normCtx, normProcs), origGoal? := some origGoal,
    seeded? := some (← IO.mkRef {}), decideCache? := some (← IO.mkRef {}) }
  -- Wire the arithmetic premise oracle (M11): the E-match discharge (in `Saturate`, which cannot
  -- import the solvers) proves a ground order premise `a ≤ b`/`a < b` from the context's bounds by
  -- running linarith/cutsat on a fresh goal in the current context. Closes `grind_issue_9125`'s
  -- `ih` whose normalized `≤ 9` premise no hypothesis matches syntactically.
  Egrind.ordProverRef.set (some (fun ty => do
    let mv ← Meta.mkFreshExprMVar ty
    let ok ← tryCatchRuntimeEx
      (do try (if ← trySolveLinarith mv.mvarId! then pure true else trySolveCutsat mv.mvarId!)
          catch _ => pure false)
      (fun _ => pure false)
    if ok then pure (some (← instantiateMVars mv)) else pure none))
  egrindCore goal p (splits := c.splits)
  replaceMainGoal []

@[tactic egrindTac]      def evalEgrind      : Tactic := evalEgrindCore
@[tactic egrindTraceTac] def evalEgrindTrace : Tactic := evalEgrindCore

initialize registerTraceClass `Egrind
initialize registerTraceClass `Egrind.debug

end Egrind
