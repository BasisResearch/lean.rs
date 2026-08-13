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
    if tgt.isAppOfArity ``Not 1 || tgt.isAppOfArity ``Ne 3 then
      goal.change (← whnfD tgt)
    else pure goal
  let (intd, goal) ← goal.intros
  if intd.size > 0 then
    trace[Egrind] "introduced {intd.size} binder(s)"
    egrindCore goal p splits resolved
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
  let keepShape : Expr → Bool := fun ty =>
    isOrderShaped ty ||
    (match ty.eq? with
     | some (_, l, r) => !(arithHead l || arithHead r)   -- neither side arithmetic: pure congruence
     | none => false)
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
  -- 1a′. **Eager closed substitution** (grind's eq-internalization effect): a hypothesis
  -- `x = e` / `e = x` with `x` a local variable and `e` CLOSED (no fvars) substitutes, so
  -- type-level occurrences ground — `n : Fin (p + 1)` with `hp : p = 1` becomes `n : Fin 2`,
  -- whose bounds/`OfNat` images the fixed-width bridge then evaluates. Closed-only keeps
  -- general goals' atom structure untouched; each subst removes a variable, so it terminates.
  do
    let subst? ← goal.withContext do
      (← getLCtx).findDeclM? fun ldecl => do
        if ldecl.isImplementationDetail then return none
        let ty ← instantiateMVars ldecl.type
        let some (_, l, r) := ty.eq? | return none
        if l.isFVar && !r.hasFVar && !r.hasExprMVar && !r.isFVar then
          return some ldecl.fvarId
        if r.isFVar && !l.hasFVar && !l.hasExprMVar && !l.isFVar then
          return some ldecl.fvarId
        return none
    if let some fid := subst? then
      let goal? ← try pure (some (← Lean.Meta.subst goal fid)) catch _ => pure none
      if let some goal' := goal? then
        trace[Egrind] "substituted a closed-equality hypothesis"
        egrindCore goal' p splits resolved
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
      let mut out : Array (Expr × Expr) := #[]
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        let some (_, l, r) := ty.eq? | continue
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
            out := out.push (cty, cpf)
      pure out
    if inj?.size > 0 then
      trace[Egrind] "asserting {inj?.size} constructor-injection fact(s)"
      let mut goal := goal
      for (ty, pf) in inj? do
        goal ← goal.assert `hinj ty pf
        let (_, g) ← goal.intro1P
        goal := g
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
            if resolved.contains fty then continue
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
            unless tys.contains ty || (fresh.map (·.2)).contains ty do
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
  -- M8 reverse exchange: equalities a solver *derives* without closing (Order's antisymmetry
  -- `pushEq`) become hypotheses, so egg's congruence closure and the other solvers can build
  -- on them (`x ≤ y, y ≤ x ⊢ f x = f y`). Only genuinely new equalities are asserted, so the
  -- recursion re-derives them, finds them present, and moves on — terminating.
  if p.en.order then
    let fresh ← goal.withContext do
      -- `tryCatchRuntimeEx`: a recursion bomb in the derived-eqs pass (a *runtime*
      -- exception plain `catch` skips) degrades to "no derived equalities".
      let eqs ← tryCatchRuntimeEx (orderDerivedEqs goal) (fun _ => pure #[])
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
      let mut goal := goal
      for (ty, pf) in fresh do
        goal ← goal.assert `heqd ty pf
        let (_, g) ← goal.intro1P
        goal := g
      egrindCore goal p splits resolved
      return
  -- Congruence / equational / refutation-by-disequality goals: the egg saturation core.
  let graphConds ← IO.mkRef (#[] : Array Expr)
  let derivedEqs ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let goalAliases ← IO.mkRef (#[] : Array Expr)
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
      -- Refutation mode: a `False` goal with an ord hypothesis is the arith case too
      -- (`2^(n+1) > 8` with `2^(n+1) ~ 8` known only to egg).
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
  let saturated ← tryCatchRuntimeEx
    (trySaturateClose goal (maxRounds := p.maxGen) (caps := p.caps)
      (onlyLocal := p.onlyLocal) (extras := p.extras) (erased := p.erased)
      (maxInstances := p.maxInstances) (graphConds? := some graphConds)
      (derivedEqs? := none) (goalAliases? := some goalAliases)
      (acProver? := if p.en.ac then
        some (fun a b => do
          let m ← mkFreshExprMVar (← mkEq a b)
          if ← trySolveAC m.mvarId! then pure (some (← instantiateMVars m)) else pure none)
      else none)
      (decideCache := p.decideCache?))
    (fun e => do
      trace[Egrind] "the egg core died ({e.toMessageData})"; pure false)
  if saturated then
      -- Forward exchange stays disabled even under the (widened) arith gate: measured twice,
      -- it costs more than it gains (grind_countP loses 3 goals to the per-branch scan while
      -- grind_cutsat_pow still fails — its eval-merge never surfaces in time). The gate +
      -- loop-safe machinery stays for a future generation-tracked pass.
    trace[Egrind] "closed via the egg saturation core"; return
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
          egrindCore subs[i].mvarId
            { p with seeded? := (← branchSeeded p), maxGen := min p.maxGen 5 }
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
          egrindCore subs[i].mvarId
            { p with seeded? := (← branchSeeded p), maxGen := min p.maxGen 5 }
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
  let target ← goal.withContext do instantiateMVars (← goal.getType)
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
  -- 4. `∧`/`↔` goals: split into the components and recurse (grind's split, goal side).
  if target.isAppOfArity ``And 2 || target.isAppOfArity ``Iff 2 then
    trace[Egrind] "splitting a ∧/↔ goal"
    let ctor := if target.isAppOfArity ``And 2 then ``And.intro else ``Iff.intro
    let subs ← goal.applyConst ctor
    for s in subs do
      egrindCore s { p with seeded? := (← branchSeeded p) } splits resolved
    return
  -- 5. refutation fallback: negate a still-open `Prop` goal (grind's core move) and derive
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
          -- M15: the retry runs the whole pipeline again with ONE new fact (`¬goal`).
          -- Refutations that need it close within few rounds; re-paying the full round
          -- budget doubled every failing goal's cost (the measured timeout tail).
          egrindCore s { p with maxGen := min p.maxGen 4 } splits resolved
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
  (" [" withoutPosition(Lean.Parser.Tactic.grindParam,*) "]")? : tactic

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
    TacticM (List Name × NameSet × NameSet × Array (Expr × Expr)) := do
  let mut extras : Array Name := #[]
  let mut erased : NameSet := {}
  let mut casesExtra : NameSet := {}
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
          | .defnInfo _ => extras := extras ++ ((← getEqnsFor? n).getD #[n])
          | .inductInfo info =>
            -- `grind [I]` on an inductive adds its intro rules: the constructors become
            -- facts/rules (`Foo.one : Foo 1` seeds `Foo 1 = True`) — and on an inductive
            -- *predicate* it also enables case-splitting its hypotheses (grind's behavior;
            -- `HasType.det` needs the `h₂` inversion, not just the intro rules).
            extras := extras ++ info.ctors.toArray
            if ← isInductivePredicate n then casesExtra := casesExtra.insert n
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
  return (extras.toList, erased, casesExtra, localFacts)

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
  let (extras, erased, casesExtra, localFacts) ←
    if stx[3].isNone then
      pure (([], {}, {}, #[]) : List Name × NameSet × NameSet × Array (Expr × Expr))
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
    casesExtra := casesExtra,
    splitIte := c.splitIte, splitImp := c.splitImp, splitIndPred := c.splitIndPred,
    maxGen := c.gen, maxInstances := c.instances,
    norm? := some (normCtx, normProcs), origGoal? := some origGoal,
    seeded? := some (← IO.mkRef {}), decideCache? := some (← IO.mkRef {}) }
  egrindCore goal p (splits := c.splits)
  replaceMainGoal []

@[tactic egrindTac]      def evalEgrind      : Tactic := evalEgrindCore
@[tactic egrindTraceTac] def evalEgrindTrace : Tactic := evalEgrindCore

initialize registerTraceClass `Egrind
initialize registerTraceClass `Egrind.debug

end Egrind
