import Lean
import Sexp
import EggExpl
import Egrind.Reify
import Egrind.Reconstruct
import Egrind.Rules
import Egrind.Saturate
import Egrind.Solvers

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
- a **case split** on a disjunction hypothesis `A ∨ B`, recursing into each branch and combining
  the per-branch proofs (grind's split logic).

All ground terms are reified in one shared run, so a free variable reifies to the same egg symbol
everywhere (atom names are assigned in encounter order, so separate runs would disagree).
-/

open Lean Meta Elab Tactic

namespace Egrind

/-- The first local hypothesis whose type is a disjunction `A ∨ B`, for case splitting. -/
def findOrHyp (goal : MVarId) : MetaM (Option FVarId) := goal.withContext do
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    if (← instantiateMVars ldecl.type).isAppOfArity ``Or 2 then
      return some ldecl.fvarId
  return none

/-- The first *undecided* `ite`/`dite` condition in the goal or a hypothesis (grind's
`splitIte`): a condition `c` with no `c`, `¬c`, or `c ∨ ¬c` hypothesis yet. The caller asserts
`Classical.em c`; the disjunction split then decides it per branch, where the `if_pos`/`if_neg`/
`dif_pos`/`dif_neg` conditional lemmas reduce the ite. -/
def findIteCond (goal : MVarId) : MetaM (Option Expr) := goal.withContext do
  let mut space : Array Expr := #[← instantiateMVars (← goal.getType)]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    space := space.push (← instantiateMVars ldecl.type)
  let decided (c : Expr) : MetaM Bool := do
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      if ty == c then return true
      if ty.isAppOfArity ``Not 1 && ty.appArg! == c then return true
      if ty.isAppOfArity ``Or 2 && ty.appFn!.appArg! == c then return true
    return false
  for sub in collectSubterms space do
    if sub.isAppOfArity ``ite 5 || sub.isAppOfArity ``dite 5 then
      let c := sub.getAppArgs[1]!
      if !c.hasLooseBVars && !(← decided c) then
        return some c
  return none

/-- The first local hypothesis a **non-branching** `cases` can decompose — a conjunction,
existential, or iff (single-constructor `Prop` structures). Destructuring exposes the
components to the solvers, the egg reifier, and the E-match loop (`h : A ∧ B` is opaque to
all three until split into `h.1`/`h.2`). -/
def findDestructHyp (goal : MVarId) : MetaM (Option FVarId) := goal.withContext do
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``Iff 2 then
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

/-- Close `goal`: saturate the incremental e-graph (equality or refutation, with in-loop
conditional/forward E-matching); else split on a disjunction hypothesis and recurse into each
branch, combining the per-branch proofs (`cases` builds the `Or.elim`). `extras` are the
tactic-argument lemmas (`egrind [thm, …]`), `erased` the tactic-argument erasures
(`egrind [-thm]`). -/
partial def egrindCore (goal : MVarId) (caps : EggCaps := {}) (en : Enabled := {})
    (onlyLocal : Bool := false) (extras : List Name := []) (erased : NameSet := {}) :
    TacticM Unit := do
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
    try
      if ← tac then trace[Egrind] "closed by the {name} solver"; return true
      return false
    catch e =>
      trace[Egrind] "the {name} solver was skipped ({e.toMessageData})"
      return false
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
    egrindCore goal caps en onlyLocal extras erased
    return
  -- 1b. a `¬(A ∨ B)` hypothesis becomes `¬A ∧ ¬B` (which step 2 then splits) — the shape
  -- `by_contra` leaves behind on a disjunctive goal.
  let notOr? ← goal.withContext do
    (← getLCtx).findDeclM? fun ldecl => do
      if ldecl.isImplementationDetail then return none
      let ty ← instantiateMVars ldecl.type
      if ty.isAppOfArity ``Not 1 && ty.appArg!.isAppOfArity ``Or 2 then
        return some ldecl.fvarId
      else return none
  if let some fid := notOr? then
    trace[Egrind] "rewriting a ¬(∨) hypothesis to ¬∧¬"
    let (pf, pfTy) ← goal.withContext do
      let pf ← mkAppM ``Iff.mp #[← mkConstWithFreshMVarLevels ``not_or, .fvar fid]
      pure (pf, ← inferType pf)
    let goal ← goal.assert `hnotor pfTy pf
    let (_, goal) ← goal.intro1P
    let goal ← goal.clear fid
    egrindCore goal caps en onlyLocal extras erased
    return
  -- 2. destructure a conjunction/existential/iff hypothesis (non-branching `cases`).
  if let some fvarId ← findDestructHyp goal then
    trace[Egrind] "destructuring a ∧/∃/↔ hypothesis"
    let subs ← goal.cases fvarId
    for s in subs do
      egrindCore s.mvarId caps en onlyLocal extras erased
    return
  if en.order    then if ← attempt "Order"        (trySolveOrder goal)    then return
  if en.ac       then if ← attempt "AC"           (trySolveAC goal)       then return
  if en.ring     then if ← attempt "CommRing"     (trySolveRing goal)     then return
  if en.linarith then if ← attempt "linarith"     (trySolveLinarith goal) then return
  if en.lia      then if ← attempt "cutsat (lia)" (trySolveCutsat goal)   then return
  -- Congruence / equational / refutation-by-disequality goals: the egg saturation core.
  if ← trySaturateClose goal (caps := caps) (onlyLocal := onlyLocal)
      (extras := extras) (erased := erased) then
    trace[Egrind] "closed via the egg saturation core"; return
  if let some fvarId ← findOrHyp goal then
    trace[Egrind] "case-splitting on a disjunction hypothesis"
    let subs ← goal.cases fvarId
    for s in subs do
      egrindCore s.mvarId caps en onlyLocal extras erased
    return
  -- 3b. grind's `splitIte`: assert `Classical.em c` for an undecided ite/dite condition; the
  -- disjunction split (step 3, next recursion) decides it per branch, and the `if_pos`/`if_neg`
  -- conditional lemmas reduce the ite there. Terminates: a decided condition is never re-found.
  if let some c ← findIteCond goal then
    trace[Egrind] "splitting on an ite/dite condition"
    let (pf, pfTy) ← goal.withContext do
      let pf ← mkAppM ``Classical.em #[c]
      pure (pf, ← inferType pf)
    let goal ← goal.assert `hite pfTy pf
    let (_, goal) ← goal.intro1P
    egrindCore goal caps en onlyLocal extras erased
    return
  let target ← goal.withContext do instantiateMVars (← goal.getType)
  -- 4. `∧`/`↔` goals: split into the components and recurse (grind's split, goal side).
  if target.isAppOfArity ``And 2 || target.isAppOfArity ``Iff 2 then
    trace[Egrind] "splitting a ∧/↔ goal"
    let ctor := if target.isAppOfArity ``And 2 then ``And.intro else ``Iff.intro
    let subs ← goal.applyConst ctor
    for s in subs do
      egrindCore s caps en onlyLocal extras erased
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
          egrindCore s caps en onlyLocal extras erased
        pure true
      catch _ => pure false
      if closed then return
  goal.withContext do
    match target.eq? with
    | some (_, lhs, rhs) =>
      throwError "egrind: could not prove `{lhs} = {rhs}` (egg's e-graph left the sides in distinct e-classes)"
    | none =>
      throwError "egrind: could not close goal (not an equality, no hypothesis contradiction, no split)\n  goal: {target}"

/-- egrind's configuration is grind's own `Config` — so grind's whole config surface
(`+flag`, `-flag`, `(field := v)`) parses unchanged. The solver toggles `order`/`ac`/`ring`/
`linarith`/`lia` map onto egrind's vendored theory solvers; the remaining grind fields are
accepted for surface parity (a corpus `grind (splits := 3) -splitIte` swap must *parse*) and
ignored where egrind has no counterpart. On top, egrind's own egg runaway caps (M4):
`iters`/`nodes`/`timeout`, each overriding a dimension of egg's saturation `Runner` when
positive. -/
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
def elabEgrindParams (params : Array Syntax) : TacticM (List Name × NameSet) := do
  let mut extras : Array Name := #[]
  let mut erased : NameSet := {}
  for p in params do
    let alt := if p.getKind == ``Lean.Parser.Tactic.grindParam then p[0] else p
    match alt.getKind with
    | ``Lean.Parser.Tactic.grindErase =>
      erased := erased.insert (← realizeGlobalConstNoOverload alt[1])
    | ``Lean.Parser.Tactic.grindLemma | ``Lean.Parser.Tactic.grindLemmaMin =>
      let t := alt[alt.getNumArgs - 1]
      match paramHeadIdent? t with
      | some id =>
        let n ← realizeGlobalConstNoOverload id
        match ← getConstInfo n with
        | .defnInfo _ => extras := extras ++ ((← getEqnsFor? n).getD #[n])
        | _           => extras := extras.push n
      | none => logWarningAt p m!"egrind: ignoring parameter (cannot extract a constant name)"
    | _ => pure ()   -- anchors (`#hex`) and anything else: no egrind counterpart
  return (extras.toList, erased)

/-- Shared evaluator for `egrind` and `egrind?`: elaborate the grind-surface config, map the
solver toggles and egg caps, collect the bracket parameters, and run `egrindCore`. -/
def evalEgrindCore (stx : Syntax) : TacticM Unit := do
  let c ← elabEgrindConfig stx[1]
  let caps : EggCaps :=
    { iters := .ofNat c.iters, nodes := .ofNat c.nodes, seconds := .ofNat c.timeout }
  let en : Enabled :=
    { order := c.order, ac := c.ac, ring := c.ring, linarith := c.linarith, lia := c.lia }
  let onlyLocal := !stx[2].isNone
  let (extras, erased) ←
    if stx[3].isNone then pure (([], {}) : List Name × NameSet)
    else elabEgrindParams stx[3][1].getSepArgs
  egrindCore (← getMainGoal) caps en onlyLocal extras erased
  replaceMainGoal []

@[tactic egrindTac]      def evalEgrind      : Tactic := evalEgrindCore
@[tactic egrindTraceTac] def evalEgrindTrace : Tactic := evalEgrindCore

initialize registerTraceClass `Egrind

end Egrind
