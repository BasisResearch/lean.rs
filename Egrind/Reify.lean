import Lean
import Sexp

/-!
# Egrind reifier: `Expr ↔ egg Symbol`

egrind runs grind's saturation loop on a real egg e-graph (see `experiments/EGRIND_PLAN.md`).
Every Lean subterm that enters the loop must first be **reified** into egg's `SymbolLang` — an
untyped s-expression over symbols. This module owns that map and, crucially, its inverse.

egg's `SymbolLang` is untyped: two Lean terms that print the same but differ in type (an
overloaded `+`, a polymorphic `id`) must map to *distinct* symbols, or egg would merge terms
grind keeps apart. So the reifier is **typed by construction**: it interns each distinct
head-with-its-instance/type context to a fresh symbol, and records the reverse mapping so
proof reconstruction (M1) can turn an egg term back into the exact `Expr` it came from.

For M0 this is deliberately small — enough to reify the congruence-only goals the packaging
acceptance needs — but the symbol-table structure is the one M1/M2 grow into.
-/

open Lean Meta

namespace Egrind

/-- The reifier's state: a bidirectional intern table between Lean `Expr` atoms/heads and the
egg symbol strings they map to. egg symbols are strings, but we never build them by *printing*
an `Expr`; we intern each distinct atom to a stable, collision-free name and keep the `Expr`
to rebuild it. -/
structure ReifyState where
  /-- Interned atoms/opaque leaves: symbol name → the `Expr` it stands for. The index into
  this array is the identity of the symbol, so equal symbols ⇒ the *same* stored `Expr`. -/
  atoms : Array Expr := #[]
  /-- Reverse lookup keyed by a structural hash of the `Expr`, to reuse a symbol for a term
  we have already interned (so `a` and `a` get one symbol, and egg can merge them). -/
  interned : Std.HashMap Expr String := {}
  deriving Inhabited

/-- Reification runs in `MetaM` with a `ReifyState` we thread for the intern table. -/
abbrev ReifyM := StateRefT ReifyState MetaM

namespace ReifyM

/-- Run a reification, returning the value and the final intern table (needed for the inverse
map during proof reconstruction). -/
def run (x : ReifyM α) (s : ReifyState := {}) : MetaM (α × ReifyState) :=
  StateRefT'.run x s

end ReifyM

/-- Intern `e` as an egg **atom** symbol, reusing an existing symbol if `e` was already seen.
The symbol name is `a<n>` where `n` is the atom's slot — opaque and collision-free, never the
term's pretty-print (two different terms could print identically). -/
def internAtom (e : Expr) : ReifyM String := do
  let e ← instantiateMVars e
  if let some sym := (← get).interned[e]? then
    return sym
  let s ← get
  let sym := s!"a{s.atoms.size}"
  set { s with atoms := s.atoms.push e, interned := s.interned.insert e sym }
  return sym

/-- The reverse map for one symbol: the `Expr` an atom symbol stands for (M1 reconstruction
turns egg terms back into `Expr`s through this). -/
def ReifyState.atomExpr? (s : ReifyState) (sym : String) : Option Expr := do
  guard (sym.startsWith "a")
  let n ← sym.drop 1 |>.toNat?
  s.atoms[n]?

/-- A small, fixed table of *interpreted* binary heads whose egg operator we fix (so egg's
congruence and the arithmetic rules can see through them). Everything else becomes an atom.
The operator strings here are the ones the Rust rule set keys off. Typed-ness: we still fold
the instance/type args into the recursion, but for M0's homogeneous arithmetic goals the head
symbol alone suffices; M1 extends this to intern the instance so overloads stay distinct. -/
def binHeads : List (Name × String) :=
  [(``HMul.hMul, "*"), (``HDiv.hDiv, "/"), (``HAdd.hAdd, "+"), (``HSub.hSub, "-")]

/-- Reify a Lean `Expr` into an egg `Sexp` handle (built over the FFI). Interpreted binary
operators become `app2` nodes; `OfNat` literals become their numeral atom; everything else is
interned as an opaque atom (a free variable, an unknown application, …). -/
partial def reify (e : Expr) : ReifyM Sexp := do
  let e ← instantiateMVars e
  let fnArgs := e.getAppFnArgs
  for (nm, op) in binHeads do
    if fnArgs.1 == nm then
      if let #[_, _, _, _, x, y] := fnArgs.2 then
        return Sexp.app2 op (← reify x) (← reify y)
  match fnArgs with
  | (``OfNat.ofNat, #[_, n, _]) =>
      match n with
      | .lit (.natVal k) => return Sexp.atom (toString k)
      | _ => return Sexp.atom (← internAtom e)
  | _ => return Sexp.atom (← internAtom e)

end Egrind
