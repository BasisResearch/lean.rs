import Lean

/-!
# Reading grind's `@[grind]` database — the "reuse the annotation database" prototype

egrind reuses exactly the theorems the user already tagged for grind: there is no `@[egg]`
attribute (see `experiments/EGRIND_PLAN.md`). This module proves that claim end to end with a
diagnostic tactic, `egrind_db`, that reads grind's live database through its **public** API —
no vendoring — and prints the E-match patterns grind would use on the current goal.

The path (all public, confirmed in `experiments/VENDORING_AUDIT.md`):
`grindExt.getState env` → `ExtensionState.ematch : Theorems EMatchTheorem`, enumerated with
`Theorems.getOrigins` + `Theorems.find`. Each `EMatchTheorem` carries its `origin`, `kind`
(the `@[grind]` modifier: `=`/`←`/`→`/…), and `patterns : List Expr`. We also report the size
of grind's `normExt` normalization simp set, the second half of grind's frontend knowledge.
-/

open Lean Meta Elab Tactic Lean.Meta.Grind

namespace Egrind

/-- The **application-head** constants in `e`: for every applied subterm `f a₁ … aₙ` (n ≥ 1),
the constant `f`. This mirrors how grind indexes E-match patterns — by the head symbol of each
application, *not* every constant — so a theorem is relevant to a goal when they share an
application head (e.g. `HAdd.hAdd`), rather than merely a ubiquitous type constant like `Nat`. -/
partial def appHeads (e : Expr) : NameSet := go e {}
where
  go (e : Expr) (acc : NameSet) : NameSet := Id.run do
    let mut acc := acc
    if e.isApp then
      if let some h := e.getAppFn.constName? then
        acc := acc.insert h
      for a in e.getAppArgs do
        acc := go a acc
    else match e with
      | .lam _ t b _ | .forallE _ t b _ => acc := go b (go t acc)
      | .mdata _ b | .proj _ _ b => acc := go b acc
      | .letE _ t v b _ => acc := go b (go v (go t acc))
      | _ => pure ()
    return acc

/-- A one-line description of an `EMatchTheorem`'s `@[grind]` kind. -/
private def kindStr : EMatchTheoremKind → String
  | .eqLhs _   => "= (by LHS)"
  | .eqRhs _   => "=_ (by RHS)"
  | .eqBoth _  => "_=_ (both)"
  | .eqBwd     => "= (bwd)"
  | .fwd       => "→ (forward)"
  | .bwd _     => "← (backward)"
  | .leftRight => "left→right"
  | .rightLeft => "right→left"
  | .default _ => "default"
  | .user      => "grind_pattern"

/-- Cache for `allEMatchTheorems`, keyed by the environment's constant count — the DB scan
walks ~10K entries and runs per goal; within one module elaboration the key changes only when
declarations land, exactly when the DB may have changed (M15). -/
initialize ematchDbCache :
    IO.Ref (Option ((Nat × Nat × Nat) × Array (Grind.Origin × EMatchTheorem))) ← IO.mkRef none

/-- Version key for the live grind E-match database. It changes after declarations or
`attribute [grind]` commands, including attribute changes that add no constants. -/
def ematchDbKey : MetaM (Nat × Nat × Nat) := do
  let env ← getEnv
  let s0 := grindExt.getState env
  return (env.header.moduleNames.size, env.constants.map₂.toList.length,
    s0.ematch.getOrigins.length)

/-- Enumerate every `@[grind]` E-match theorem, newest origin first, as `(origin, theorem)`. -/
def allEMatchTheorems : MetaM (Array (Grind.Origin × EMatchTheorem)) := do
  -- The key must see `attribute [grind]` commands too — they extend the grind extension
  -- WITHOUT adding constants, so a same-file egrind call before the attribute would
  -- otherwise pin a stale DB for every later call.
  let s0 := grindExt.getState (← getEnv)
  let key ← ematchDbKey
  if let some (k, cached) := ← ematchDbCache.get then
    if k == key then return cached
  let mut out := #[]
  for origin in s0.ematch.getOrigins do
    for thm in s0.ematch.find origin do
      out := out.push (origin, thm)
  ematchDbCache.set (some (key, out))
  return out

/-- Print the grind E-match patterns for the current goal: every tagged theorem whose pattern
mentions a symbol the goal mentions, with its `@[grind]` kind and patterns; then the full DB
size and the `normExt` simp-set size. Does not change the goal — a diagnostic. -/
elab "egrind_db" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  let goalSyms := appHeads target
  let thms ← allEMatchTheorems
  let mut relevant : Array MessageData := #[]
  for (origin, thm) in thms do
    let patSyms := thm.patterns.foldl (init := ({} : NameSet)) fun s p => s.union (appHeads p)
    let isRelevant := patSyms.any fun n => goalSyms.contains n
    if isRelevant then
      -- grind patterns are open terms with loose bvars; `ppExpr` would reduce and panic.
      -- `Grind.ppPattern` renders grind's pattern encoding (bvars, don't-cares) safely.
      let pats := thm.patterns.map (ppPattern ·)
      let patLine := MessageData.joinSep pats (m!", ")
      relevant := relevant.push m!"• {origin.pp}  [{kindStr thm.kind}]\n    patterns: {patLine}"
  -- Cap the printed set so the diagnostic stays readable; report the true total.
  let shown := relevant.toList.take 20
  let body := MessageData.joinSep shown (m!"\n")
  let more := if relevant.size > 20 then m!"\n  … and {relevant.size - 20} more relevant" else m!""
  let normThms ← normExt.getTheorems
  let normCount : Nat := normThms.lemmaNames.fold (init := 0) fun n _ => n + 1
  logInfo m!"grind DB — {relevant.size} of {thms.size} @[grind] E-match theorems are relevant \
    to this goal (share an application head); normExt simp set has {normCount} lemmas.\n\
    {body}{more}"

end Egrind
