import Lean
import Sexp

/-!
# Egrind reifier: `Expr ↔ egg Symbol`

egrind runs grind's saturation loop on a real egg e-graph (see `experiments/EGRIND_PLAN.md`).
Every Lean subterm that enters the loop is **reified** into egg's `SymbolLang` — an untyped
s-expression over symbols. This module owns that map for both the **goal** and the **rewrite
patterns** reified from grind's equational theorems.

The scheme is *content-derived*, so the goal reifier and the (separately-run) pattern reifiers
agree on shared structure without sharing state:

- an application `f a₁ … aₙ` → `(⟨sym f⟩ a₁' … aₙ')`, reifying **every** argument (type and
  instance args included — that is what keeps overloads distinct, the typed-ness the plan asks
  for, and it makes egg-child *i* line up 1:1 with Lean app-arg *i* for reconstruction);
- a constant `c` → the symbol `c` (its name — globally unique, so patterns and goal agree);
- a literal → `#⟨value⟩`;
- a free variable → a **pattern variable** `?vᵢ` when it is one of a theorem's bound variables
  (pattern mode), else an interned opaque atom `a⟨n⟩` (goal mode).

Reconstruction never needs the inverse: it replays egg's steps onto the real goal `Expr`.
-/

open Lean Meta

namespace Egrind

/-- Build an n-ary egg node `(op c₀ c₁ …)` from a head symbol and its children (the FFI exposes
only fixed-arity `app1`/`app2`, so we grow the node with `pushArg`). -/
def Sexp.mk (op : String) (children : List Sexp) : Sexp :=
  children.foldl (fun acc c => acc.push_arg c) (Sexp.mk_app op)

/-- Reifier state: the intern table for goal-local opaque leaves (free variables and anything
we don't structurally descend into). Content-derived symbols (constants, literals) need no
state; only opaque leaves are interned, keyed by `Expr` so equal leaves share a symbol.
`symToExpr` additionally records symbol → `Expr` for *every* symbol met (opaque leaves and
constant heads alike) — the **inverse-reification** surface e-class E-matching (M7c) parses
egg-derived terms back through. (Two constants at different universe instantiations share one
symbol; the inverse keeps the first — imprecision is sound, a mismatched candidate just fails
unification later.) -/
structure ReifyState where
  atoms     : Array Expr := #[]
  interned  : Std.HashMap Expr String := {}
  symToExpr : Std.HashMap String Expr := {}
  deriving Inhabited

abbrev ReifyM := StateRefT ReifyState MetaM

/-- Run a reification. -/
def ReifyM.run (x : ReifyM α) (s : ReifyState := {}) : MetaM (α × ReifyState) :=
  StateRefT'.run x s

/-- Intern an opaque leaf `e` as a stable atom symbol `a⟨n⟩`, reusing it if seen before. -/
def internAtom (e : Expr) : ReifyM String := do
  let e ← instantiateMVars e
  if let some sym := (← get).interned[e]? then
    return sym
  let s ← get
  let sym := s!"a{s.atoms.size}"
  set {
    s with
    atoms := s.atoms.push e
    interned := s.interned.insert e sym
    symToExpr := s.symToExpr.insert sym e }
  return sym

/-- Record a content-derived symbol's `Expr` in the inverse map (first writer wins). -/
def recordSym (sym : String) (e : Expr) : ReifyM Unit :=
  modify fun s =>
    if s.symToExpr.contains sym then s
    else { s with symToExpr := s.symToExpr.insert sym e }

/-- Sanitize a Lean name into an egg symbol token (no whitespace / parens / leading `?`, which
egg reserves for pattern variables). -/
def symOfName (n : Name) : String :=
  let s := n.toString
  let s := s.map fun c => if c == ' ' || c == '(' || c == ')' then '_' else c
  if s.startsWith "?" then "_" ++ s else s

/-- Reify `e` into an egg `Sexp`. `patVar?` decides how a free variable is rendered: `some i`
makes it the pattern variable `?vᵢ` (theorem-bound variables), `none` interns it as an opaque
goal atom. The two modes share this one walk so the goal and a rewrite's patterns are reified
identically. -/
partial def reifyWith (patVar? : FVarId → Option Nat)
    (instVar? : Option (Expr → ReifyM (Option Nat)) := none) : Expr → ReifyM Sexp := fun e => do
  let e ← instantiateMVars e
  match e with
  | .mdata _ b => reifyWith patVar? instVar? b
  | .lit (.natVal k) => return Sexp.atom s!"#{k}"
  | .lit (.strVal s) => return Sexp.atom s!"#str:{s}"
  | .fvar fid =>
    match patVar? fid with
    | some i => return Sexp.atom s!"?v{i}"
    | none   =>
      -- **Proof irrelevance** (M16): all proofs of one proposition share an atom (keyed by the
      -- *type*), so congruence sees through proof arguments (`q n h` with dependent `h`).
      -- Replay stays sound: proof irrelevance is definitional in Lean's kernel, so the
      -- residual proof-position differences vanish under `isDefEq`.
      if ← isProof e then
        return Sexp.atom (← internAtom (mkApp2 (mkConst `«egrind.proof») (← inferType e) (mkConst `«egrind.proof»)))
      else
        return Sexp.atom (← internAtom e)
  | .const n _ =>
    recordSym (symOfName n) e
    return Sexp.atom (symOfName n)
  | _ =>
    if e.isApp then
      let fn := e.getAppFn
      let args := e.getAppArgs
      -- `ite`/`dite` reify WITHOUT their type/`Decidable` children: a rewrite inside the
      -- instance argument is ill-typed until the condition child catches up, so egg must not
      -- see the instance at all (replay re-synthesizes it via `ite_congr` when the condition
      -- changes). Children: [cond, then, else] — `childAt?`/`setChild` know this mapping.
      if (e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5) then
        let op := if e.isAppOfArity ``ite 5 then "ITE" else "DITE"
        let children ← [args[1]!, args[3]!, args[4]!].mapM (reifyWith patVar? instVar?)
        return Sexp.mk op children
      match fn with
      | .const n _ =>
        recordSym (symOfName n) fn
        -- **Instance wildcards** (pattern mode): a class-generic lemma's instance-position
        -- arguments (and the instance paths inside its `0`/`1` literals) never match the
        -- goal's structurally-different-but-defeq spellings. Canonical wildcard variables
        -- (same instance expr → same var, so LHS/RHS stay linked) make the pattern
        -- spelling-blind; replay re-checks with `isDefEq`, so laxness is sound.
        -- **Drop proof arguments** from the reified application: a proof position (a bound
        -- `h : i < as.length` in `as[i]'h`) is irrelevant to congruence, but keying it by its
        -- (variable-dependent) type made `as[i]'h1` and `as[i_1]'h2` distinct even once egg
        -- learns `i = i_1`, so the getElem congruence never fired (`grind_ematch_theorem_activation`,
        -- `grind_mark_nested_proofs_bug`). Dropping it is sound — reconstruction replays through the
        -- real term and recovers the proof positions by `isDefEq`, so a wrong merge fails cleanly.
        let children ← do
          match instVar? with
          | none => args.toList.filterMapM fun a => do
              if ← (try isProof a catch _ => pure false) then pure none
              else pure (some (← reifyWith patVar? instVar? a))
          | some iv => do
            let finfo ← try pure (some (← Lean.Meta.getFunInfo fn)) catch _ => pure none
            args.toList.zipIdx.filterMapM fun (a, i) => do
              if ← (try isProof a catch _ => pure false) then return none
              let isInst := match finfo with
                | some fi => i < fi.paramInfo.size && fi.paramInfo[i]!.isInstImplicit
                | none => false
              if isInst then
                if let some idx ← iv a then
                  pure (some (Sexp.atom s!"?v{idx}"))
                else pure (some (← reifyWith patVar? instVar? a))
              else pure (some (← reifyWith patVar? instVar? a))
        return Sexp.mk (symOfName n) children
      | .fvar fid =>
        -- A free-variable head (e.g. a hypothesis's function `f` in `f a`): reify structurally
        -- with the variable's *own* symbol as the operator, so `f a` exposes its argument `a`
        -- and congruence over a hypothesis `a = b` can fire. A theorem-bound head must FAIL:
        -- egg's `SymbolLang` has no variable-headed operators — `(?f ?a)` silently fails to
        -- parse as a rewrite, so a lemma like `map_cons` (RHS applies `?f`) would be counted
        -- an egg rule yet never fire *and* be excluded from the Lean-side matchers. Failing
        -- here routes it to stored-pattern/conditional matching instead.
        let head ← match patVar? fid with
          | some _ => throwError "egrind reify: variable-headed application (not egg-expressible)"
          | none   => internAtom (mkFVar fid)
        let children ← args.toList.mapM (reifyWith patVar? instVar?)
        return Sexp.mk head children
      | _ => return Sexp.atom (← internAtom e)
    else
      -- Sorts, binders, projections we don't descend into: opaque atoms (proofs keyed by type,
      -- as above).
      if ← (try isProof e catch _ => pure false) then
        return Sexp.atom (← internAtom (mkApp2 (mkConst `«egrind.proof») (← inferType e) (mkConst `«egrind.proof»)))
      else
        return Sexp.atom (← internAtom e)

/-- Reify a goal subterm: free variables become opaque atoms. -/
def reify (e : Expr) : ReifyM Sexp :=
  reifyWith (fun _ => none) none e

end Egrind
