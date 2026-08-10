import Lean
import Sexp
import EggRun

/-!
# E2: reify a real goal `Expr` into an egg `Sexp`, then drive egg on it.

A tactic sees a goal `Expr` (e.g. `a * 2 / 2 = a`), not surface s-expression syntax. This
probe walks the `Expr` into a live `Sexp` handle: arithmetic operators become `app2` nodes,
`OfNat` numerals and free variables become atoms. Then it runs real egg on the reified LHS
and reports whether egg's extracted best matches the reified RHS. Reification only here; a
sound close is E3's job (this leaves the goal via `sorry`).
-/

open Lean Meta Elab Tactic

/-- Walk a Lean arithmetic `Expr` into an egg `Sexp` handle (built over the FFI). -/
partial def reify (e : Expr) : MetaM Sexp := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, x, y]) => return Sexp.app2 "*" (← reify x) (← reify y)
  | (``HDiv.hDiv, #[_, _, _, _, x, y]) => return Sexp.app2 "/" (← reify x) (← reify y)
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) => return Sexp.app2 "+" (← reify x) (← reify y)
  | (``HSub.hSub, #[_, _, _, _, x, y]) => return Sexp.app2 "-" (← reify x) (← reify y)
  | (``OfNat.ofNat, #[_, n, _]) =>
      match n with
      | .lit (.natVal k) => return Sexp.atom (toString k)
      | _ => reifyAtom e
  | _ => reifyAtom e
where
  /-- Leaf: a free variable becomes an atom named by its user name; anything else opaque. -/
  reifyAtom (e : Expr) : MetaM Sexp := do
    if e.isFVar then
      return Sexp.atom (← e.fvarId!.getUserName).toString
    else
      return Sexp.atom s!"?{(← ppExpr e)}"

/-- E2 probe tactic: reify both sides of an equality, run egg on the LHS, report. -/
elab "egrind_probe" : tactic => do
  let goal ← instantiateMVars (← getMainTarget)
  match goal.getAppFnArgs with
  | (``Eq, #[_, lhs, rhs]) =>
      let sl ← reify lhs
      let sr ← reify rhs
      let bestL := (EggRun.run sl).best
      let bestR := (EggRun.run sr).best
      logInfo m!"reified  LHS = {sl.render}   RHS = {sr.render}\n\
                 egg best(LHS) = {bestL.render}   best(RHS) = {bestR.render}\n\
                 naive (best(L) == RHS)?          {bestL.render == sr.render}\n\
                 canonical (best(L) == best(R))?  {bestL.render == bestR.render}"
      evalTactic (← `(tactic| sorry))
  | _ => throwError "egrind_probe: goal is not an equality"

-- Real goals with free variables, reified and sent to egg at elaboration time.
example (a : Nat) : a * 2 / 2 = a := by egrind_probe
example (x : Nat) : x * 1 + 0 = x := by egrind_probe
example (p q : Nat) : (p + q) * 1 = q + p := by egrind_probe
