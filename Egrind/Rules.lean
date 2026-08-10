import Lean
import Sexp
import RuleSet
import Egrind.Reify
import Egrind.Db

/-!
# M1.C: sourcing egg rewrite rules from Lean equational theorems

egrind reuses grind's *knowledge*: the theorems the user tagged `@[grind]`. This module reifies
an equational theorem `∀ xs, lhs = rhs` into an egg rewrite — the theorem's bound variables `xs`
become egg pattern variables `?vᵢ`, and `lhs`/`rhs` are reified with the same content-derived
symbol scheme as the goal (`Egrind.Reify`), so patterns and goal terms line up. The rule is
*named by the theorem's declaration*, so when egg uses it in an explanation, reconstruction
(`Egrind.Reconstruct`) maps the step straight back to that theorem's proof.

Only **unconditional** equations are sourced here (a binder of `Prop` type = a side condition →
skipped for M1; conditional/forward theorems are M2's in-loop E-matching). A theorem that does
not reify cleanly is skipped — fewer rules is sound (egrind proves fewer goals, never a wrong
one).
-/

open Lean Meta

namespace Egrind

/-- Reify an equational theorem `name : ∀ xs, lhs = rhs` into an egg rewrite `(ruleName, lhsPat,
rhsPat)`. Returns `none` if the theorem is not an unconditional equation or does not reify. -/
def reifyLemma (name : Name) : MetaM (Option (String × String × String)) := do
  let info ← getConstInfo name
  forallTelescope info.type fun xs body => do
    -- Reject side conditions: any bound variable of `Prop` type is a hypothesis (M2 territory).
    for x in xs do
      if ← Meta.isProp (← inferType x) then return none
    let some (_, lhs, rhs) := body.eq? | return none
    -- Map each bound variable to a pattern variable `?vᵢ`.
    let idxOf : Std.HashMap FVarId Nat :=
      xs.zipIdx.foldl (fun m (x, i) => m.insert x.fvarId! i) {}
    let patVar? := fun fid => idxOf[fid]?
    let (lpat, _) ← ReifyM.run (reifyWith patVar? lhs)
    let (rpat, _) ← ReifyM.run (reifyWith patVar? rhs)
    return some (name.toString, lpat.render, rpat.render)

/-- A small built-in set of unconditional `Nat` identities, so the common arithmetic goals close
even before any `@[grind]` lemma is consulted. These are ordinary theorems, reified exactly like
any DB-sourced one — no hardcoded egg rules. -/
def builtinLemmas : List Name :=
  [``Nat.mul_comm, ``Nat.add_comm, ``Nat.mul_one, ``Nat.one_mul,
   ``Nat.add_zero, ``Nat.zero_add, ``Nat.mul_zero, ``Nat.zero_mul,
   ``Nat.add_assoc, ``Nat.mul_assoc]

/-- Goal-relevant `@[grind]` **equational** theorems: those whose kind is equational and whose
declaration shares an application head with the goal. Returns their declaration names, to be
reified like any other lemma. -/
def gatherGrindEqLemmas (goal : Expr) : MetaM (List Name) := do
  let goalSyms := appHeads goal
  let thms ← allEMatchTheorems
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  for (origin, thm) in thms do
    let isEq := match thm.kind with
      | .eqLhs _ | .eqRhs _ | .eqBoth _ | .eqBwd => true
      | _ => false
    if isEq then
      if let .decl d := origin then
        unless seen.contains d do
          let patSyms := thm.patterns.foldl (init := ({} : NameSet)) fun s p => s.union (appHeads p)
          if patSyms.any (goalSyms.contains ·) then
            out := out.push d
            seen := seen.insert d
  return out.toList

/-- Build an egg `RuleSet` by reifying each lemma, skipping those that don't fit egg's
static-rewrite model. -/
def buildRuleSet (lemmas : List Name) : MetaM RuleSet := do
  let mut rs := RuleSet.empty ()
  for name in lemmas do
    if let some (rn, l, r) ← reifyLemma name then
      rs := rs.push rn l r
  return rs

/-- The relevant facts in the local context, for the refutation loop: equality hypotheses (to
assert into egg as ground rewrites) and disequality hypotheses (potential contradictions). Each
carries a stable rule name and the hypothesis's own proof term (an `fvar`), so reconstruction
maps an egg step back to it. -/
structure LocalFacts where
  /-- `(ruleName, a, b, proof : a = b)` — asserted into egg as the ground rewrite `a ⇝ b`. -/
  eqs  : Array (String × Expr × Expr × Expr) := #[]
  /-- `(a, b, proof : a ≠ b)` — a contradiction if egg makes `a` and `b` equal. -/
  neqs : Array (Expr × Expr × Expr) := #[]

/-- Collect equality and disequality hypotheses from the local context. -/
def gatherLocalFacts : MetaM LocalFacts := do
  let mut facts : LocalFacts := {}
  let mut i := 0
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, a, b) := ty.eq? then
      facts := { facts with eqs := facts.eqs.push (s!"hyp{i}", a, b, ldecl.toExpr) }
      i := i + 1
    else
      -- A disequality is `Ne a b` or `¬ (a = b)`, both unfolding to `(a = b) → False`.
      let neq? : Option (Expr × Expr) :=
        match ty.getAppFnArgs with
        | (``Ne, #[_, a, b]) => some (a, b)
        | (``Not, #[p]) => match p.eq? with
          | some (_, a, b) => some (a, b)
          | none => none
        | _ => none
      if let some (a, b) := neq? then
        facts := { facts with neqs := facts.neqs.push (a, b, ldecl.toExpr) }
  return facts

end Egrind
