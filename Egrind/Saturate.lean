import Lean
import Sexp
import EGraph
import EggExpl
import Egrind.Reify
import Egrind.Rules
import Egrind.Reconstruct
import Egrind.Split

/-!
# M2 remainder: saturating in-loop E-matching on the incremental e-graph

M1 closed a goal in **one shot**: assemble every rule/fact, hand both sides to a fresh egg
e-graph, read the answer. This module makes egrind *saturate* — the shape grind actually has —
driving the persistent `EGraph` handle (`rust/src/egrind.rs`) across rounds:

1. reify the goal, hypotheses, and disequalities onto **one** e-graph (shared atom table);
2. set the static **equational** rules (grind's unconditional equations, reified) — egg applies
   these to fixpoint itself, including congruence, on every `saturate`;
3. loop: `saturate`; check closure (goal equality, or a disequality egg has contradicted); if
   open, run **one round of Lean-level E-matching** for the theorems egg's static-rewrite model
   can't take — *conditional equations* (`H → l = r`) and *forward* rules (`→`) — producing
   ground instances, each backed by a **real Lean proof**, and assert them into the e-graph;
4. stop at closure, at a fixpoint (a round adds nothing new), or at a round cap.

The saturation payoff over M1's single round: an instance derived in round *k* introduces new
terms (its RHS) and new facts (a forward conclusion), which trigger further matches in round
*k+1* — conditional/forward rules chaining off each other and off egg's derived equalities.

**Soundness is unchanged from M1.** Every asserted fact carries a closed Lean proof; the assert
name resolves back to it during reconstruction, which replays egg's explanation onto the real
goal term and lets the kernel check the result. Matching happens in Lean against real `Expr`s
(goal/hypothesis subterms + instance RHSs), so no e-class→`Expr` inversion is needed; matching
against egg-*derived* terms (full e-class E-matching) remains the inverse-reification extension.
-/

open Lean Meta

namespace Egrind

/-- One E-match instance: an equation `lhs = rhs` with its closed Lean proof, plus — for a
forward rule whose conclusion is a general proposition — the underlying `(prop, proof)` fact, so
later rounds can discharge premises against it (forward chaining). -/
structure MatchInst where
  lhs     : Expr
  rhs     : Expr
  eqProof : Expr                    -- proof of `lhs = rhs`
  fact?   : Option (Expr × Expr) := none  -- (prop, proof) for forward-derived facts

/-- Prove a **match-overlap condition** `∀ …, x₁ = pat₁ → … → False` (M10, grind's
`MatchCond.lean`): after introducing the binders, find an equation whose LHS has a *known*
value in the context (`x = c`) conflicting with the pattern — different constructors
(`noConfusion`) or decidably distinct closed values — and close `False` from the clash. This
is how a `match` congruence equation's overlap premises discharge when `casesMatch` did not
provide them as hypotheses. -/
def proveMatchCond? (ty : Expr) : MetaM (Option Expr) := do
  let ty := if ty.isAppOfArity ``Lean.Grind.PreMatchCond 1 then ty.appArg! else ty
  unless Lean.Meta.Grind.isMatchCondCandidate ty do return none
  if ty.hasExprMVar then return none
  let env ← getEnv
  let isCtor (n : Name) : Bool := match env.find? n with
    | some (.ctorInfo _) => true
    | _ => false
  forallTelescope ty fun xs body => do
    unless body.isConstOf ``False do return none
    for x in xs do
      let xty ← instantiateMVars (← inferType x)
      let some (_, l, r) := xty.eq? | continue
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let hty ← instantiateMVars ldecl.type
        let some (_, hl, hr) := hty.eq? | continue
        unless hl == l do continue
        -- `hr` (the known value) vs `r` (the pattern instance): a decidable clash?
        let pf? ← try
          let eqCR ← mkEqTrans (← mkEqSymm ldecl.toExpr) x   -- : hr = r
          match hr.getAppFn.constName?, r.getAppFn.constName? with
          | some c1, some c2 =>
            if c1 != c2 && isCtor c1 && isCtor c2 then
              pure (some (← mkNoConfusion (mkConst ``False) eqCR))
            else pure none
          | _, _ =>
            if !hr.hasFVar && !r.hasFVar then
              let ne ← mkAppM ``Ne #[hr, r]
              let dp ← mkDecideProof ne
              Meta.check dp
              pure (some (mkApp dp eqCR))
            else pure none
        catch _ => pure none
        if let some fls := pf? then
          return some (← mkLambdaFVars xs fls)
    return none

/-- The M11 arithmetic-premise oracle: `evalEgrindCore` wires `trySolveLinarith`/`trySolveCutsat`
in here so `dischargePrem` (which `Saturate` cannot call directly without a cycle) can discharge a
ground order premise (`a ≤ b`/`a < b`/…) from the context's bounds when no hypothesis matches
syntactically and `decide` cannot close it. -/
initialize ordProverRef : IO.Ref (Option (Expr → MetaM (Option Expr))) ← IO.mkRef none

/-- Discharge a premise `ty` (which may still carry pattern metavariables — unification binds
them): a matching local hypothesis, a matching **derived** fact from an earlier round, a
reflexivity-provable equation (`a = b` with the sides unifiable — how a `match` congruence
premise `h :: t = ?head :: ?tail` binds its pattern variables after `subst`), or a decidable
ground truth. Returns the proof, or `none`. -/
def dischargePrem (ty : Expr) (derived : Array (Expr × Expr))
    (eqProver? : Option (Expr → Expr → MetaM (Option Expr)) := none) : MetaM (Option Expr) := do
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if ← isDefEq ldecl.type ty then return some ldecl.toExpr
  for (dty, dpf) in derived do
    if ← isDefEq dty ty then return some dpf
  if let some (_, a, b) := ty.eq? then
    if ← checkpointDefEq (isDefEq a b) then
      return some (← mkEqRefl (← instantiateMVars a))
    -- Egg-backed discharge: the premise may hold only *in the e-graph* (`(a && b) = true`
    -- through `a && b ~ c ~ true`) — ask egg and reconstruct the proof (kernel-checked).
    if let some prover := eqProver? then
      let a ← instantiateMVars a
      let b ← instantiateMVars b
      unless a.hasExprMVar || b.hasExprMVar do
        if let some pf ← prover a b then return some pf
  -- Egg-backed **disequality** discharge (grind's diseq propagation): a premise `u ≠ v`
  -- follows from a local disequality `hne : x ≠ y` when egg proves `u = x` and `v = y`
  -- (either orientation): `fun (h : u = v) => hne ((ux.symm.trans h).trans vy)`.
  do
    let neBody? : Option (Expr × Expr) :=
      match ty.getAppFnArgs with
      | (``Ne, #[_, u, v]) => some (u, v)
      | (``Not, #[p]) => p.eq?.map fun (_, u, v) => (u, v)
      | _ => none
    if let some (u, v) := neBody? then
      if let some prover := eqProver? then
        let u ← instantiateMVars u
        let v ← instantiateMVars v
        unless u.hasExprMVar || v.hasExprMVar do
          for ldecl in ← getLCtx do
            if ldecl.isImplementationDetail then continue
            let hty ← instantiateMVars ldecl.type
            let xy? : Option (Expr × Expr) :=
              match hty.getAppFnArgs with
              | (``Ne, #[_, x, y]) => some (x, y)
              | (``Not, #[p]) => p.eq?.map fun (_, x, y) => (x, y)
              | _ => none
            if let some (x, y) := xy? then
              for (x', y', flipped) in [(x, y, false), (y, x, true)] do
                let pf? ← do
                  let some pfux ← prover u x' | pure none
                  let some pfvy ← prover v y' | pure none
                  withLocalDeclD `h (← mkEq u v) fun h => do
                    let exy ← mkEqTrans (← mkEqSymm pfux) (← mkEqTrans h pfvy)
                    let exy ← if flipped then mkEqSymm exy else pure exy
                    let falsePf := mkApp ldecl.toExpr exy
                    pure (some (← mkLambdaFVars #[h] falsePf))
                if let some pf := pf? then
                  return some (← mkExpectedTypeHint pf ty)
  if let some pf ← proveMatchCond? (← instantiateMVars ty) then return some pf
  if !(← instantiateMVars ty).hasExprMVar then
    try
      -- `mkDecideProof` does not itself verify that `decide ty` evaluates to `true` (an open
      -- `Prop` yields a proof the kernel rejects); `check` validates it here, so a failed
      -- decide degrades to "premise not discharged" instead of poisoning an instance.
      let pf ← mkDecideProof (← instantiateMVars ty)
      Meta.check pf
      return some pf
    catch _ => pure ()
  -- **Arithmetic premise oracle** (M11), last resort: a ground order premise (`a ≤ 9` from a
  -- normalized `< 10`, or an indexed-access bound) that follows from the context's bounds but no
  -- hypothesis matches syntactically and `decide` can't close (a variable bound) is proved by
  -- linarith/cutsat. After `decide` so the cheap paths keep their axiom set.
  if !(← instantiateMVars ty).hasExprMVar then
    let isOrd := match ty.getAppFnArgs with
      | (``LE.le, _) | (``LT.lt, _) | (``GE.ge, _) | (``GT.gt, _) => true
      | _ => false
    if isOrd then
      if let some prover ← ordProverRef.get then
        if let some pf ← tryCatchRuntimeEx (prover (← instantiateMVars ty)) (fun _ => pure none) then
          if ← (do try Meta.check pf; isDefEq (← inferType pf) (← instantiateMVars ty) catch _ => pure false) then
            return some pf
  -- Egg-backed **order** discharge (grind's arith-through-congruence), true last resort: a bound
  -- premise `a R b` (`j < (as.set i v).size`) follows from a local order hypothesis `a' R b'`
  -- (`j < as.size`) of the *same* relation when egg proves `a = a'` and `b = b'` — here the
  -- derived `(as.set i v).size = as.size` from `size_set`, which the hypothesis/`decide`/cutsat
  -- paths above all miss (it lives in egg, not the context). Compose
  -- `Eq.mpr (congr : (a R b) = (a' R b')) h'`; `Meta.check` keeps a mis-built proof from poisoning.
  do
    let relArgs? : Option (Name × Array Expr) :=
      match ty.getAppFnArgs with
      | (r@``LT.lt, args) | (r@``LE.le, args) | (r@``GT.gt, args) | (r@``GE.ge, args) =>
        if args.size ≥ 2 then some (r, args) else none
      | _ => none
    if let some (rel, args) := relArgs? then
      if let some prover := eqProver? then
        let a ← instantiateMVars args[args.size-2]!
        let b ← instantiateMVars args[args.size-1]!
        unless a.hasExprMVar || b.hasExprMVar do
          let fnHead := mkAppN ty.getAppFn (args[0:args.size-2])   -- `@LT.lt α inst`
          for ldecl in ← getLCtx do
            if ldecl.isImplementationDetail then continue
            let (hr, hargs) := (← instantiateMVars ldecl.type).getAppFnArgs
            if hr == rel && hargs.size == args.size then
              let pf? ← try
                let some pfa ← prover a hargs[hargs.size-2]! | pure none      -- a = a'
                let some pfb ← prover b hargs[hargs.size-1]! | pure none      -- b = b'
                let congr ← mkCongr (← mkCongrArg fnHead pfa) pfb            -- (a R b) = (a' R b')
                pure (some (← mkAppM ``Eq.mpr #[congr, ldecl.toExpr]))
              catch _ => pure none
              if let some pf := pf? then
                if ← (do try Meta.check pf; isDefEq (← inferType pf) ty catch _ => pure false) then
                  return some pf
  return none

/-- Discharge every `Prop` premise among `mvars` (binding pattern variables by unification), then
require every non-`Prop` pattern variable to be assigned — synthesizing **class instances**
(`Decidable`, `Inhabited`, arithmetic classes, …) for those left free, as grind's theorem
instantiation does. `false` if any premise can't be discharged or a pattern variable stays free
(the instance would be too general). -/
def dischargeAll' (mvars : Array Expr) (derived : Array (Expr × Expr))
    (eqProver? : Option (Expr → Expr → MetaM (Option Expr)) := none) :
    MetaM (Option (Array Expr)) := do
  -- Pass 1: discharge premises; matching a premise against a fact binds its pattern variables.
  -- Premises that cannot be discharged are *collected* (the caller may assert a partial
  -- instance, M10) rather than failing outright.
  let mut remaining : Array Expr := #[]
  for mv in mvars do
    let mid := mv.mvarId!
    if ← mid.isAssigned then continue
    let ty ← instantiateMVars (← inferType mv)
    if ← isProp ty then
      match ← dischargePrem ty derived eqProver? with
      | some p => mid.assign p
      | none   => remaining := remaining.push mv
  -- Pass 2: every non-`Prop` pattern variable must now be pinned down (classes by synthesis).
  for mv in mvars do
    let mid := mv.mvarId!
    unless ← mid.isAssigned do
      let ty ← instantiateMVars (← inferType mv)
      unless ← isProp ty do
        if (← isClass? ty).isSome then
          match ← trySynthInstance ty with
          | .some inst => mid.assign inst
          | _ => return none
        else return none
  return some remaining

@[inherit_doc dischargeAll']
def dischargeAll (mvars : Array Expr) (derived : Array (Expr × Expr))
    (eqProver? : Option (Expr → Expr → MetaM (Option Expr)) := none) : MetaM Bool := do
  match ← dischargeAll' mvars derived eqProver? with
  | some remaining => return remaining.isEmpty
  | none => return false

/-- An E-match source: a proof term and its (∀/→-structured) type. Either a DB theorem
(`pf` a constant) or a **local hypothesis** (`pf` an fvar) — M7(a): `h : ∀ x, x ∈ s → P x`
E-matches exactly like a tagged lemma, its instances justified by `h` itself. -/
structure MatchSource where
  pf : Expr
  ty : Expr

/-- The match source for a DB theorem, by name. -/
def MatchSource.ofName (n : Name) : MetaM MatchSource := do
  let pf ← mkConstWithFreshMVarLevels n
  return { pf, ty := ← inferType pf }

/-- Refresh a constant source's universe metavariables (each match *attempt* must instantiate a
polymorphic lemma independently). A hypothesis source is returned unchanged. -/
def MatchSource.fresh (src : MatchSource) : MetaM MatchSource := do
  if let .const n _ := src.pf then
    let pf ← mkConstWithFreshMVarLevels n
    return { pf, ty := ← inferType pf }
  return src

/-- E-match a **conditional equational** source `∀ xs, H → l = r` by unifying its LHS against
each known term, then discharging the premises. Each success is a ground `l[σ] = r[σ]`. -/
def ematchEqCond (src : MatchSource) (known : Array Expr) (derived : Array (Expr × Expr))
    (eqProver? : Option (Expr → Expr → MetaM (Option Expr)) := none) :
    MetaM (Array MatchInst) := do
  -- Head prefilter: a constant-headed LHS pattern can only match a subterm with the same head
  -- (up to reducible unfolding, which we deliberately forgo). This keeps `isDefEq` from
  -- unfolding e.g. a `match` auxiliary against every unrelated subterm — pattern matching cost
  -- grows with the theorem count, and the congruence equations (M5) made it bite.
  let headConst? : Option Name ← do
    let (_, _, body) ← forallMetaTelescope src.ty
    let lhs? : Option Expr := match body.eq? with
      | some (_, l, _) => some l
      | none => match body.heq? with
        | some (_, l, _, _) => some l
        | none => none
    pure <| lhs?.bind fun l => l.getAppFn.constName?
  let mut out : Array MatchInst := #[]
  for sub in known do
    unless sub.isApp do continue
    -- Marker-containing candidates are egg-side match targets only: the Lean matcher
    -- MATERIALIZES instances, and a `«egrind.proof»` marker in an instantiated argument
    -- throws unknown-constant out of `unifyPattern`/`inferType` — the crash that killed
    -- ~180 mathlib files (miscounted as passes by the old error classifier).
    if hasProofMarker sub then continue
    if let some h := headConst? then
      unless sub.isAppOf h do continue
    let src ← src.fresh
    let (mvars, _, body) ← forallMetaTelescope src.ty
    -- Equational conclusion: `l = r`, or `HEq l r` (the `match` congruence equations conclude
    -- in `HEq`; when the instantiated sides' types agree — every non-dependent motive —
    -- `eq_of_heq` recovers the `Eq`, else the instance is skipped, which is sound).
    let (isHEq, lhsPat, rhsPat) ← match body.eq? with
      | some (_, l, r) => pure (false, l, r)
      | none => match body.heq? with
        | some (_, l, _, r) => pure (true, l, r)
        | none => return out   -- not equational: nothing to do
    unless ← tryCatchRuntimeEx (unifyPattern lhsPat sub) (fun _ => pure false) do continue
    unless ← dischargeAll mvars derived eqProver? do continue
    let pf := mkAppN src.pf mvars
    let pf? ← if isHEq then
        try pure (some (← mkAppM ``eq_of_heq #[← instantiateMVars pf]))
        catch _ => pure none   -- genuinely heterogeneous: skip
      else pure (some pf)
    let some pf := pf? | continue
    -- `headBeta` the RHS: a congruence-equation RHS instantiates to `(fun … => …) args`,
    -- which would reify as an opaque redex; the beta-reduced form is defeq, so the proof
    -- still applies at reconstruction.
    out := out.push {
      lhs := ← instantiateMVars lhsPat, rhs := (← instantiateMVars rhsPat).headBeta,
      eqProof := ← instantiateMVars pf }
  return out

/-- The local propositional hypotheses as `(type, proof)` facts — trigger sources for forward
rules, alongside the derived facts from earlier rounds. -/
def propHyps : MetaM (Array (Expr × Expr)) := do
  let mut out : Array (Expr × Expr) := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if ← isProp ldecl.type then out := out.push (ldecl.type, ldecl.toExpr)
  return out

/-- E-match a **forward** theorem `∀ xs, H₁ → … → concl` (non-equational conclusion). We
*enumerate* the first premise over every candidate fact (local hypotheses **and** earlier
rounds' derived facts) — binding pattern variables per choice — then discharge the remaining
premises. Enumerating (rather than greedily taking the first match) is what lets a forward rule
chain: a fact derived in round *k* becomes a trigger source in round *k+1*. On success the
conclusion is proved and asserted to the e-graph as `concl = True` (forward-to-`True`), with the
underlying `(concl, proof)` recorded for the next round. -/
def ematchForward (src : MatchSource) (known : Array Expr) (derived : Array (Expr × Expr))
    (eqProver? : Option (Expr → Expr → MetaM (Option Expr)) := none) :
    MetaM (Array MatchInst) := do
  let (mvars0, _, body0) ← forallMetaTelescope src.ty
  if body0.eq?.isSome || body0.heq?.isSome then return #[]  -- equational: `ematchEqCond`'s
  unless ← isProp body0 do return #[]
  unless (← mvars0.anyM fun mv => do isProp (← inferType mv)) do
    -- **Premiseless** prop rules (M10): a closed fact (`Foo.one : Foo 1`) seeds directly;
    -- a ∀-fact (`∀ n, P (f n)`) instantiates by matching its *conclusion* against known
    -- propositional terms.
    if mvars0.isEmpty then
      let pf := src.pf
      return #[{ lhs := body0, rhs := mkConst ``True, eqProof := ← mkEqTrue pf,
                 fact? := some (body0, pf) }]
    let mut out : Array MatchInst := #[]
    for sub in known do
      unless sub.isApp do continue
      unless (← try isProp sub catch _ => pure false) do continue
      let src ← src.fresh
      let (mvars, _, body) ← forallMetaTelescope src.ty
      unless ← unifyPattern body sub do continue
      unless ← dischargeAll mvars derived eqProver? do continue
      let concl ← instantiateMVars body
      let pf ← instantiateMVars (mkAppN src.pf mvars)
      out := out.push { lhs := concl, rhs := mkConst ``True, eqProof := ← mkEqTrue pf,
                        fact? := some (concl, pf) }
    return out
  let sources := (← propHyps) ++ derived
  let mut out : Array MatchInst := #[]
  -- Direct discharge: every premise may be provable *outright* — decide, egg equality, or a
  -- graph-derived disequality (`(d ≠ b → p)` where `d ≠ b` follows from `a ≠ c` under
  -- `a ~ b, c ~ d`) — with no existing fact to bind the first premise to.
  do
    let src ← src.fresh
    let (mvars, _, body) ← forallMetaTelescope src.ty
    if ← dischargeAll mvars derived eqProver? then
      let concl ← instantiateMVars body
      unless concl.hasExprMVar do
        let pf ← instantiateMVars (mkAppN src.pf mvars)
        out := out.push {
          lhs := concl, rhs := mkConst ``True, eqProof := ← mkEqTrue pf
          fact? := some (concl, pf) }
  for (srcTy, srcPf) in sources do
    let src ← src.fresh
    let (mvars, _, body) ← forallMetaTelescope src.ty
    -- Bind the first premise to this source, then discharge the rest.
    let mut firstPrem? : Option MVarId := none
    for mv in mvars do
      if firstPrem?.isNone then
        if ← isProp (← inferType mv) then firstPrem? := some mv.mvarId!
    let some fp := firstPrem? | continue
    unless ← isDefEq (← fp.getType) srcTy do continue
    fp.assign srcPf
    unless ← dischargeAll mvars derived eqProver? do continue
    let concl ← instantiateMVars body
    let pf ← instantiateMVars (mkAppN src.pf mvars)   -- : concl
    out := out.push {
      lhs := concl, rhs := mkConst ``True, eqProof := ← mkEqTrue pf, fact? := some (concl, pf) }
  return out

/-- Open a grind E-match **pattern** (M7b): instantiate its loose bound variables with the
theorem telescope's metavariables (`#i` ↦ `mvars[numParams - 1 - i]`, grind's de Bruijn
convention), unwrap ground-pattern annotations, and replace each `[grind_dontcare]` marker with
a fresh metavariable (every occurrence distinct). -/
partial def openPattern (mvars : Array Expr) (numParams : Nat) (pat : Expr) : MetaM Expr := do
  let subst := ((mvars.toList.take numParams).reverse).toArray
  go (pat.instantiate subst)
where
  go (e : Expr) : MetaM Expr := do
    if let some g := Lean.Meta.Grind.groundPattern? e then return g
    if Lean.Meta.Grind.isPatternDontCare e then return ← mkFreshExprMVar none
    match e with
    | .app f a => return .app (← go f) (← go a)
    | .mdata d b => return .mdata d (← go b)
    | .lam n t b bi => return .lam n (← go t) (← go b) bi
    | .forallE n t b bi => return .forallE n (← go t) (← go b) bi
    | _ => return e

/-- E-match a DB theorem via its **stored patterns** (grind-faithful, M7b): open the theorem's
telescope, open each stored pattern over it, enumerate assignments matching *every* pattern
against the known terms (multi-pattern — shared variables constrain across patterns, grind's
`EMatchTheoremKind` multi-pattern semantics), discharge the remaining premises, and emit the
instance: equational conclusions as `l = r`, propositional ones as `concl = True` (with the
underlying fact recorded for forward chaining). Instances whose premises cannot be discharged
from the context/derived facts are skipped — sound, since every emitted instance carries a
closed proof. -/
def ematchStored (thm : Lean.Meta.Grind.EMatchTheorem) (known : Array Expr)
    (derived : Array (Expr × Expr))
    (eqProver? : Option (Expr → Expr → MetaM (Option Expr)) := none) :
    MetaM (Array MatchInst) := do
  let proof ← match thm.proof with
    | .const n _ => mkConstWithFreshMVarLevels n
    | p => do
      let us ← thm.levelParams.toList.mapM fun _ => mkFreshLevelMVar
      pure (p.instantiateLevelParams thm.levelParams.toList us)
  let (mvars, _, body) ← forallMetaTelescope (← inferType proof)
  if mvars.size < thm.numParams then return #[]
  let pats ← thm.patterns.mapM (openPattern mvars thm.numParams)
  let emit (matched : Array Expr) : MetaM (Option MatchInst) := do
    let some remaining ← dischargeAll' mvars derived eqProver? | return none
    if remaining.isEmpty then
      let pf := mkAppN proof mvars
      match body.eq? with
      | some (_, l, r) =>
        return some { lhs := ← instantiateMVars l, rhs := (← instantiateMVars r).headBeta,
                      eqProof := ← instantiateMVars pf }
      | none =>
        let body ← instantiateMVars body
        if body.heq?.isSome then return none
        unless ← isProp body do return none
        let pf ← instantiateMVars pf
        -- Prefer the *matched goal term* as the asserted fact over the reconstructed `body`:
        -- a stored pattern's fresh metavars (a dependent type index `Fin ?m`) are decoupled from
        -- `body`'s structural spelling (`Fin (?n+1)`), so after `?n := 2` `body` reduces to
        -- `Fin (2+1)` where the goal has `Fin 3` — defeq, but a *different* reified egg symbol, so
        -- `body = True` never merges with the goal's node and the refutation misses. The matched
        -- sub IS the goal term; coerce the (defeq) proof onto it so the fact lands on egg's node.
        -- Cost gate (mathlib M15): the `isDefEq` fires only when the matched term and `body`
        -- actually differ structurally — the overwhelmingly common case (`body` == the matched
        -- application) short-circuits on `==`, so this adds no defeq cost to ordinary Prop matches;
        -- only a genuine dependent-index mismatch (`Fin (2+1)` vs `Fin 3`) pays for the check.
        let lhs ← if matched.size == 1 && !(matched[0]! == body) && (← isDefEq matched[0]! body) then
            pure matched[0]! else pure body
        let pf := if lhs == body then pf else mkExpectedPropHint pf lhs
        return some { lhs, rhs := mkConst ``True, eqProof := ← mkEqTrue pf,
                      fact? := some (lhs, pf) }
    -- **Partial instance** (M10): grind asserts a not-fully-discharged instance as the
    -- implication `H₁' → … → concl` and lets propagation/splitting finish it. Abstract the
    -- undischarged premise metavariables into lambda binders (assign each to a fresh local),
    -- and seed the implication as a `= True` fact — the M8 machinery and `splitImp` take over.
    else if remaining.size ≤ 2 then
      let tys ← remaining.mapM fun mv => do instantiateMVars (← inferType mv)
      if tys.any (·.hasExprMVar) then return none   -- premise depends on an unbound pattern var
      let decls : Array (Name × (Array Expr → MetaM Expr)) :=
        tys.map fun ty => (`hprem, fun _ => pure ty)
      withLocalDeclsD decls fun fvars => do
        for mv in remaining, fv in fvars do
          mv.mvarId!.assign fv
        let pf ← instantiateMVars (mkAppN proof mvars)
        let body ← instantiateMVars body
        if body.heq?.isSome || body.eq?.isSome then return none
        unless ← isProp body do return none
        let lam ← mkLambdaFVars fvars pf
        let implTy ← mkForallFVars fvars body
        if implTy.hasExprMVar then return none
        return some { lhs := implTy, rhs := mkConst ``True, eqProof := ← mkEqTrue lam,
                      fact? := some (implTy, lam) }
    else return none
  let rec search (ps : List Expr) (matched : Array Expr) : MetaM (Array MatchInst) := do
    match ps with
    | [] => return match ← emit matched with | some i => #[i] | none => #[]
    | p :: rest => do
      let mut acc : Array MatchInst := #[]
      for sub in known do
        unless sub.isApp do continue
        -- Marker candidates are egg-side targets only (see `ematchEqCond`): materializing
        -- an instance around a `«egrind.proof»` marker throws unknown-constant.
        if hasProofMarker sub then continue
        let s ← saveState
        let more ← tryCatchRuntimeEx
          (do
            if ← unifyPattern p sub then search rest (matched.push sub) else pure #[])
          (fun _ => pure #[])   -- e.g. a projection over an untyped don't-care: skip
        restoreState s
        acc := acc ++ more
      return acc
  search pats #[]

/-- Goal-relevant `@[grind]` theorems for **stored-pattern** matching: those whose pattern
symbols all occur among the known terms' application heads (grind's activation condition), and
which the egg-rewrite path can't already take (`reifyLemma = none`). -/
def gatherStoredThms (knownHeads : NameSet) : MetaM (Array Lean.Meta.Grind.EMatchTheorem) := do
  let thms ← allEMatchTheorems
  let mut out : Array Lean.Meta.Grind.EMatchTheorem := #[]
  let mut seen : Std.HashSet Name := {}
  for (origin, thm) in thms do
    -- Activation: every stored pattern's head constant occurs among the known heads. (The
    -- entry's `symbols` field is the *remaining-to-activate* set relative to grind's symbol
    -- index — empty for already-indexed entries — so the patterns are the ground truth here.)
    if thm.patterns.isEmpty then continue
    let active := thm.patterns.all fun p => match p.getAppFn.constName? with
      | some n => knownHeads.contains n
      | none => false
    unless active do continue
    if let Lean.Meta.Grind.Origin.decl d := origin then
      unless seen.contains d do
        seen := seen.insert d
        if (← reifyLemma d).isNone then
          out := out.push thm
  return out

/-- The local hypotheses that E-match like DB lemmas (M7a): a `∀`/`→`-headed `Prop` whose
telescope has a `Prop` premise — conditional equations (`∀ x, 0 < x → f x = x`) and forward
implications (`∀ x, x ∈ s → P x`). (Unconditional `∀`-equations became egg rules instead, and
plain `A → B` is the preamble's modus ponens; both would be redundant here, but harmless.) -/
def gatherHypSources : MetaM (Array MatchSource) := do
  let mut out : Array MatchSource := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    unless ty.isForall do continue
    unless ← isProp ty do continue
    -- Premise-carrying implications AND premiseless ∀-facts (`h : ∀ x, p x` instantiates by
    -- conclusion-matching known props — grind activates local foralls the same way). The
    -- equational ∀-hyps also land here; `ematchForward` returns nothing for them (they ride
    -- the hypRules egg path instead).
    out := out.push { pf := ldecl.toExpr, ty }
  return out

/-- M7c — **e-class E-matching** via egg's own `Pattern::search`. A conditional equational
source's LHS is reified as an egg *pattern* over the loop's shared atom table (binder `i` ↦
`?v{i}`); egg searches it against the live e-graph, matching **inside** e-classes — a trigger
like `f (g ?n)` may exist only as an e-node spanning two classes, invisible to any term-level
subterm scan. Each substitution's variable classes come back as representative s-expressions,
parsed to `Expr`s through the inverse table; the theorem is instantiated, premises discharged,
and the instance emitted with its closed proof (a bad candidate just fails — sound). -/
def ematchEclass (src : MatchSource) (eg : EGraph) (rstate : ReifyState)
    (derived : Array (Expr × Expr))
    (eqProver? : Option (Expr → Expr → MetaM (Option Expr)) := none) :
    MetaM (Array MatchInst × ReifyState) := do
  let (patStr?, rstate) ← try
      forallTelescope src.ty fun xs body => do
        -- Equational sources pattern on the LHS; **prop-conclusion** sources (premiseless
        -- ∀-facts like `prefix_append : l <+: l ++ t`) pattern on the conclusion itself —
        -- the matching instance may exist only in-graph (`l₁ ++ (l₂ ++ l₃)` matches the
        -- pattern only through its assoc-variant node).
        let pat ← match body.eq? with
          | some (_, lhs, _) => pure lhs
          | none =>
            if (← Meta.isProp body) && body.isApp && !body.eq?.isSome then pure body
            else return (none, rstate)
        unless pat.isApp do return (none, rstate)
        let idxOf : Std.HashMap FVarId Nat :=
          xs.zipIdx.foldl (fun m (x, i) => m.insert x.fvarId! i) {}
        -- Instance wildcards, numbered past the binders (matching-only: any binding is
        -- fine, reconstruction re-unifies) — the lemma's concrete instance spelling would
        -- never match the goal node's.
        let instCtr ← IO.mkRef xs.size
        let instVar? : Expr → ReifyM (Option Nat) := fun _ => do
          let i ← instCtr.get
          instCtr.set (i + 1)
          return some i
        let (p, rstate) ← ReifyM.run (reifyWith (fun fid => idxOf[fid]?) (some instVar?) pat) rstate
        return (some p.render, rstate)
    catch _ => pure (none, rstate)
  let some patStr := patStr? | return (#[], rstate)
  let lines ← eg.search_pattern patStr
  let attemptLine (line : String) : MetaM (Option MatchInst) := do
    let src ← src.fresh
    let (mvars, _, body) ← forallMetaTelescope src.ty
    let some (_, lhsPat, rhsPat) := body.eq? | return none
    for field in line.splitOn "\t" do
      if field.startsWith "#" then continue   -- the matched e-class id (unused here)
      let parts := field.splitOn " "
      let v :: sexpToks := parts | return none
      unless v.startsWith "?v" do return none
      let some i := (v.drop 2).toString.toNat? | return none
      if i ≥ mvars.size then continue   -- instance wildcard: unconstrained
      if h : i < mvars.size then
        let some e := parseClassRepr? rstate (" ".intercalate sexpToks) | return none
        -- The inverse map keeps one universe instantiation per symbol, so a parsed candidate
        -- can be ill-typed (`List.nil.{u} Nat`) — and argwise unification does NOT reliably
        -- reject it: it assigns the lemma's mvars piecemeal and mints an ill-typed instance
        -- that later poisons replay. Relevel + typecheck before unifying.
        let some e ← relevelChecked e | return none
        unless ← isDefEq mvars[i] e do return none
      else return none
    unless ← dischargeAll mvars derived eqProver? do return none
    return some { lhs := ← instantiateMVars lhsPat, rhs := (← instantiateMVars rhsPat).headBeta,
                  eqProof := ← instantiateMVars (mkAppN src.pf mvars) }
  let attemptPropLine (line : String) : MetaM (Option MatchInst) := do
    let src ← src.fresh
    let (mvars, _, body) ← forallMetaTelescope src.ty
    if body.eq?.isSome then return none
    for field in line.splitOn "\t" do
      if field.startsWith "#" then continue
      let parts := field.splitOn " "
      let v :: sexpToks := parts | return none
      unless v.startsWith "?v" do return none
      let some i := (v.drop 2).toString.toNat? | return none
      if i ≥ mvars.size then continue   -- instance wildcard: unconstrained
      if h : i < mvars.size then
        let some e := parseClassRepr? rstate (" ".intercalate sexpToks) | return none
        let some e ← relevelChecked e | return none
        unless ← isDefEq mvars[i] e do return none
      else return none
    unless ← dischargeAll mvars derived eqProver? do return none
    let concl ← instantiateMVars body
    if concl.hasExprMVar then return none
    let pf ← instantiateMVars (mkAppN src.pf mvars)
    return some { lhs := concl, rhs := mkConst ``True, eqProof := ← mkEqTrue pf,
                  fact? := some (concl, pf) }
  let mut out : Array MatchInst := #[]
  for line in lines.splitOn "\n" do
    if line.isEmpty then continue
    let s ← saveState
    match ← try attemptLine line catch _ => pure none with
    | some inst => out := out.push inst
    | none =>
      match ← try attemptPropLine line catch _ => pure none with
      | some inst => out := out.push inst
      | none => pure ()
    restoreState s
  return (out, rstate)

/-- One round of Lean-level E-matching: the named theorems (built-ins, tactic arguments, match
congruence equations) and eligible local hypotheses via conclusion matching, plus the
DB theorems via **stored-pattern** matching (M7b). -/
def ematchRound (thms : List Name) (stored : Array Lean.Meta.Grind.EMatchTheorem)
    (known : Array Expr) (derived : Array (Expr × Expr))
    (eqProver? : Option (Expr → Expr → MetaM (Option Expr)) := none) :
    MetaM (Array MatchInst) := do
  let mut out : Array MatchInst := #[]
  let mut sources : Array MatchSource := #[]
  for thm in thms do
    sources := sources.push (← MatchSource.ofName thm)
  sources := sources ++ (← gatherHypSources)
  for src in sources do
    -- Skipping a source on any exception (runtime included) is sound: fewer instances,
    -- never a wrong one.
    out := out ++ (← tryCatchRuntimeEx (ematchEqCond src known derived eqProver?)
      (fun _ => pure #[]))
    out := out ++ (← tryCatchRuntimeEx (ematchForward src known derived eqProver?)
      (fun _ => pure #[]))
  for thm in stored do
    -- A malformed-for-us pattern (e.g. a projection over a don't-care of unknown type) throws
    -- mid-match; skipping the theorem is sound (fewer instances, never a wrong one).
    out := out ++ (← tryCatchRuntimeEx (ematchStored thm known derived eqProver?)
      (fun _ => pure #[]))
  return out

/-- egg runaway caps, surfaced as `egrind` tactic options (M4). Each dimension overrides egg's
`Runner` default only when **positive**; `0` keeps egg's default. Tighter caps are always sound
(egg saturates less → egrind proves fewer goals, never a wrong one). -/
structure EggCaps where
  iters   : Int64 := 0
  nodes   : Int64 := 0
  seconds : Int64 := 0
  deriving Inhabited, Repr

/-- Everything the loop threads between rounds. -/
structure Loop where
  eg        : EGraph
  rstate    : ReifyState                        -- shared atom table (persists across rounds)
  hypProofs : Std.HashMap String Expr           -- assert name → its Lean proof
  known     : Array Expr                        -- E-match search space (grows with instance RHSs)
  derived   : Array (Expr × Expr)               -- forward-derived (prop, proof) facts
  seen      : Std.HashSet Expr                  -- dedup instances by LHS
  lemmas    : List Name                         -- candidate theorems for the Lean matcher
  stored    : Array Lean.Meta.Grind.EMatchTheorem := #[]  -- DB theorems, stored-pattern matched
  ruleNames : NameSet                           -- egg static rules already installed
  count     : Nat                               -- fresh assert-name counter
  onlyLocal : Bool := false                     -- `only`: suppress the ambient `@[grind]` DB
  extras    : List Name := []                   -- tactic-argument lemmas (`egrind [thm, …]`)
  erased    : NameSet := {}                     -- tactic-argument erasures (`egrind [-thm]`)
  hypRules  : Array (String × String × String) := #[]  -- local ∀-equation hyps as egg rules
  maxInstances : Nat := 1000                    -- grind's `Config.instances` budget (M10)
  releveled : Std.HashMap Expr (Option Expr) := {}  -- relevel-check results (reprs repeat per round)
  parsedLines : Std.HashMap String (Option Expr) := {}  -- repr-line → parsed Expr (M15: lines are stable strings; re-parsing the full dump every round was measured cost)
  decideFailed : Std.HashSet Expr := {}         -- closed reprs whose ground decision failed
  /-- Cross-call ground-decision cache (M15): closed props' decide results are context-free,
  but every `egrindCore` round (and every split branch) rebuilds the loop state — without
  this, the same ground ords re-decide each round, the dominant fixed-width heartbeat cost. -/
  decideCache : Option (IO.Ref (Std.HashMap Expr (Option (Bool × Expr)))) := none

/-- Reify `e` (goal mode) in the loop's shared atom table, returning the loop with the table
advanced. -/
def Loop.reify (st : Loop) (e : Expr) : MetaM (Sexp × Loop) := do
  let (s, rstate) ← ReifyM.run (Egrind.reify e) st.rstate
  return (s, { st with rstate })

/-- Refresh the egg static rule set: gather goal/known-relevant unconditional `@[grind]`
equations (plus built-ins), and re-install if any are new. Under `only` the ambient `@[grind]`
equational database is suppressed — egg saturates with just the built-ins and the ground facts
(hypotheses), mirroring grind's `only` mode. -/
def Loop.refreshRules (st : Loop) : MetaM Loop := do
  let mut lemmaNames : Array Name := builtinLemmas.toArray ++ st.extras.toArray
  unless st.onlyLocal do
    -- One DB scan over the union of heads (a per-term scan re-walked the ~10K-theorem DB
    -- `known.size` times per round — the dominant per-goal cost before this).
    let heads := st.known.foldl (fun s e => s.union (appHeads e)) ({} : NameSet)
    -- Rarity-ordered gather + cap (M15): a ubiquitous head (`LE.le` at mathlib scale)
    -- activates hundreds of rules; installing them all costs the gather AND the egg
    -- saturation. Keep the most specific 256; log the truncation (no silent caps).
    let gathered ← gatherGrindEqLemmas heads
    let keep := gathered.take 256
    if gathered.length > 256 then
      trace[Egrind] "rule gather capped: keeping 256 of {gathered.length} (rarity-ordered)"
    for n in keep do lemmaNames := lemmaNames.push n
  let mut names := st.ruleNames
  let mut changed := false
  for n in lemmaNames do
    if st.erased.contains n then continue
    unless names.contains n do names := names.insert n; changed := true
  if changed then
    trace[Egrind.debug] "refreshRules: {names.size} rule name(s)"
    let mut rs ← buildRuleSet names.toList
    -- Local ∀-equation hypotheses ride along on every install (`set_rules` replaces the set).
    for (n, l, r) in st.hypRules do
      rs := rs.push n l r
    st.eg.set_rules rs
  return { st with ruleNames := names }

/-- The egg-backed premise prover (M9) as a `Loop` method: a premise equality that holds in
the e-graph discharges with a reconstructed, kernel-checked proof. -/
def Loop.eqProver (st : Loop) (l r : Expr) : MetaM (Option Expr) := do
  try
    let ((sl, sr), _) ← ReifyM.run (do pure (← Egrind.reify l, ← Egrind.reify r)) st.rstate
    unless ← st.eg.are_equal sl sr do return none
    let expl ← st.eg.explain sl sr
    let (cur, proof) ← reconstruct l expl st.hypProofs (rstate? := some st.rstate)
    unless ← isDefEq cur r do return none
    return some (← mkExpectedTypeHint proof (← mkEq l r))
  catch _ => return none

/-- Try to reconstruct a kernel-checked proof that egg's derivation closes the goal, given egg
now equates the sides. Returns the goal-closing proof term, or `none` if reconstruction/`isDefEq`
rejects it (a wrong egg proof from loose reification fails here — never closes a false goal). -/
def closeEquality (lhs rhs : Expr) (sl sr : Sexp) (target : Expr) (st : Loop) :
    MetaM (Option Expr) := do
  unless ← st.eg.are_equal sl sr do return none
  let expl ← st.eg.explain sl sr
  let (cur, proof) ← reconstruct lhs expl st.hypProofs (rstate? := some st.rstate)
  unless ← isDefEq cur rhs do return none
  return some (← mkExpectedTypeHint proof target)

/-- Try to close by refuting a disequality egg has contradicted: `h : a ≠ b` but egg makes
`a = b`, so `h (egg-proof) : False` closes the goal. -/
def closeRefutation (a b hproof : Expr) (sa sb : Sexp) (target : Expr) (st : Loop) :
    MetaM (Option Expr) := do
  unless ← st.eg.are_equal sa sb do return none
  let expl ← st.eg.explain sa sb
  let (cur, proof) ← reconstruct a expl st.hypProofs (rstate? := some st.rstate)
  unless ← isDefEq cur b do return none
  let eqAB ← mkEq a b
  let falseProof := mkApp hproof (← mkExpectedTypeHint proof eqAB)
  if ← isDefEq target (mkConst ``False) then return some (← mkExpectedTypeHint falseProof target)
  return some (← mkExpectedTypeHint (← mkAppOptM ``False.elim #[target, falseProof]) target)

/-- Try to close a **propositional** goal by forward-to-`True`: if a forward rule has established
`target = True` in the e-graph, `of_eq_true (egg-proof : target = True) : target` closes it. This
is what lets forward reasoning discharge a bare `Prop` goal (e.g. `Rel a c` from transitivity),
not just feed equalities. -/
def closeProp (target : Expr) (starget sTrue : Sexp) (st : Loop) : MetaM (Option Expr) := do
  unless ← st.eg.are_equal starget sTrue do return none
  let expl ← st.eg.explain starget sTrue
  let (cur, proof) ← reconstruct target expl st.hypProofs (rstate? := some st.rstate)   -- proof : target = cur
  unless ← isDefEq cur (mkConst ``True) do return none
  let proofTrue ← mkExpectedTypeHint proof (← mkEq target (mkConst ``True))
  return some (← mkAppM ``of_eq_true #[proofTrue])

/-- The `ite`/`dite` **conditions living only in the e-graph** (e.g. introduced by a
`filter_cons` instance), parsed back through the inverse table — split candidates the
goal/hypothesis subterm scan cannot see (M11). -/
def graphIteConds (eg : EGraph) (rstate : ReifyState) : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  for pat in ["(ITE ?v0 ?v1 ?v2)", "(DITE ?v0 ?v1 ?v2)"] do
    for line in (← eg.search_pattern pat).splitOn "\n" do
      if line.isEmpty then continue
      for f in line.splitOn "\t" do
        if f.startsWith "#" then continue
        let toks := f.splitOn " "
        let v :: rest := toks | continue
        unless v == "?v0" do continue
        if let some c := parseClassRepr? rstate (" ".intercalate rest) then
          if let some c ← relevelChecked c then
            unless out.contains c do out := out.push c
  return out

/-- M16 **dependent-app bridging**: close a propositional goal `f a₁ … aₙ` from a hypothesis
`f b₁ … bₙ` whose arguments differ, proving value arguments equal via the e-graph and
discharging *dependent* arguments through `mkHCongrWithArity`'s heterogeneous congruence
(proof irrelevance for proofs, local `HEq` hypotheses for data). This is grind's HEq-aware
congruence closure, which the untyped e-graph cannot express: in `q (a/0) h₁` vs `q 0 h₂`
the `h` child's *type* depends on the argument being rewritten, so egg either sees distinct
atoms (no merge) or would go through ill-typed intermediates. -/
def tryDepBridge (prop : Expr) (st : Loop) : MetaM (Option Expr) := do
  unless prop.isApp do return none
  let f := prop.getAppFn
  unless f.isConst do return none
  let gargs := prop.getAppArgs
  -- Local `HEq` facts, for dependent (non-proof) argument pairs.
  let mut pool : Array (Expr × Expr × Expr) := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, a, _, b) := ty.heq? then
      pool := pool.push (a, b, ldecl.toExpr)
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let hty ← instantiateMVars ldecl.type
    unless hty.isApp && hty.getAppFn == f && hty.getAppNumArgs == gargs.size do continue
    if hty == prop then continue
    unless ← (try isProp hty catch _ => pure false) do continue
    let pf? ← try
      let ct ← Meta.mkHCongrWithArity f gargs.size
      let (mvars, _, _) ← forallMetaTelescope ct.type
      let hargs := hty.getAppArgs
      let mut idx := 0
      let mut ok := true
      for i in [0:ct.argKinds.size] do
        unless ok do break
        match ct.argKinds[i]! with
        | .fixed =>
          ok := hargs[i]! == gargs[i]! && (← isDefEq mvars[idx]! hargs[i]!)
          idx := idx + 1
        | .fixedNoParam =>
          ok := hargs[i]! == gargs[i]!
        | .eq =>
          let a := hargs[i]!
          let b := gargs[i]!
          let epf? ← if a == b then pure (some (← mkEqRefl a)) else st.eqProver a b
          match epf? with
          | none => ok := false
          | some epf =>
            ok := (← isDefEq mvars[idx]! a) && (← isDefEq mvars[idx+1]! b)
                  && (← isDefEq mvars[idx+2]! epf)
          idx := idx + 3
        | .heq =>
          let a := hargs[i]!
          let b := gargs[i]!
          let hpf? ←
            if a == b then pure (some (← mkAppM ``HEq.refl #[a]))
            else if (← isProof a) && (← isProof b) then
              pure (some (← mkAppM ``proof_irrel_heq #[a, b]))
            else do
              let mut found : Option Expr := none
              for (x, y, hp) in pool do
                if found.isNone && x == a && y == b then
                  found := some hp
                else if found.isNone && x == b && y == a then
                  found := some (← mkAppM ``HEq.symm #[hp])
              pure found
          match hpf? with
          | none => ok := false
          | some hpf =>
            ok := (← isDefEq mvars[idx]! a) && (← isDefEq mvars[idx+1]! b)
                  && (← isDefEq mvars[idx+2]! hpf)
          idx := idx + 3
        | .cast | .subsingletonInst =>
          ok := (← isDefEq mvars[idx]! hargs[i]!) && (← isDefEq mvars[idx+1]! gargs[i]!)
          idx := idx + 2
      if !ok then pure none
      else
        let heqPf := mkAppN ct.proof (← mvars.mapM instantiateMVars)
        let eqPf ← mkAppM ``eq_of_heq #[heqPf]
        pure (some (← mkAppM ``Eq.mp #[eqPf, ldecl.toExpr]))
    catch _ => pure none
    if let some pf := pf? then return some pf
  return none

/-- The saturation loop: saturate, test closure, else E-match one round and recurse. Assigns
`goal` and returns `true` on closure; `false` at a fixpoint or the round cap. -/
partial def satLoop (goal : MVarId) (target : Expr)
    (goalEq? : Option (Expr × Expr × Sexp × Sexp))
    (goalProp? : Option (Expr × Sexp)) (sTrue sFalse : Sexp)
    (neqs : Array (Expr × Expr × Expr × Sexp × Sexp))
    (maxRounds : Nat) (caps : EggCaps) (st : Loop) (round : Nat)
    (graphConds? : Option (IO.Ref (Array Expr)) := none)
    (derivedEqs? : Option (IO.Ref (Array (Expr × Expr × Expr))) := none)
    (derivedFacts? : Option (IO.Ref (Array (Expr × Expr))) := none)
    (goalAliases? : Option (IO.Ref (Array Expr)) := none)
    (acProver? : Option (Expr → Expr → MetaM (Option Expr)) := none) : MetaM Bool := do
  -- On a non-closing exit, expose the graph-derived ite conditions using the *current* atom
  -- table — the caller's pre-loop table cannot parse atoms interned mid-loop.
  let exitOpen (st : Loop) : MetaM Bool := do
    if let some ref := graphConds? then
      ref.set (← graphIteConds st.eg st.rstate)
    -- M16: **goal-alias export** — ord-shaped known props egg equates with the (bare-prop)
    -- goal (`p ↔ z + x < 3*z` internalized as `p ~ (z+x<3z)`). The caller proves the alias
    -- with the integer solvers and recurses; the solvers never see the alias as a goal
    -- otherwise.
    if let some ref := goalAliases? then
      if let some (prop, sprop) := goalProp? then
        let mut out : Array Expr := #[]
        for e in st.known do
          if out.size ≥ 4 then break
          if e != prop && (e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4) then
            let hit ← try
              let (se, _) ← ReifyM.run (Egrind.reify e) st.rstate
              st.eg.are_equal se sprop
            catch _ => pure false
            if hit then out := out.push e
        ref.set out
    -- M16: **egg→solver forward exchange** — ground equalities egg derived between known
    -- arithmetic terms are reconstructed and exposed; `egrindCore` asserts them as hypotheses
    -- so the integer solvers (which cannot see egg's classes) get e.g.
    -- `sizeOf ⟨a,b⟩ = 1 + sizeOf a + sizeOf b`.
    if let some ref := derivedEqs? then
      let mut out : Array (Expr × Expr × Expr) := #[]
      let arith : Array Expr ← st.known.filterM fun e => do
        -- Free variables included: the valuable `sizeOf a = a`-style exchanges pair an
        -- application with a bare variable.
        unless e.isApp || e.isFVar do return false
        let ty ← try inferType e catch _ => pure (mkConst ``Unit)
        pure (ty.isConstOf ``Nat || ty.isConstOf ``Int)
      -- Hard gate: the pairwise scan + reconstruction is quadratic; only small term sets.
      let arith := if arith.size > 16 then #[] else arith
      for i in [0:arith.size] do
        if out.size ≥ 8 then break
        for j in [i+1:arith.size] do
          if out.size ≥ 8 then break
          let a := arith[i]!
          let b := arith[j]!
          -- Differing heads only: same-head pairs are congruence noise the solvers don't
          -- need; the valuable exchanges are cross-shape (`sizeOf ⟨a,b⟩ = 1 + …`).
          if a.getAppFn == b.getAppFn then continue
          let pf? ← try
            let ((sa, sb), _) ← ReifyM.run (do pure (← Egrind.reify a, ← Egrind.reify b)) st.rstate
            if ← st.eg.are_equal sa sb then
              let expl ← st.eg.explain sa sb
              let (cur, proof) ← reconstruct a expl st.hypProofs (rstate? := some st.rstate)
              if ← isDefEq cur b then
                pure (some (← mkExpectedTypeHint proof (← mkEq a b)))
              else pure none
            else pure (none : Option Expr)
          catch _ => pure none
          if let some pf := pf? then out := out.push (a, b, pf)
      ref.set out
    -- M8 **equality-instance export**: the E-match-derived equality instances accumulated in
    -- `st.derived` (a symmetry `PP … = PP …` an `ih` produced, etc.) are handed to the caller so
    -- `egrindCore` re-asserts them as hypotheses the theory solvers (ring/module) can use.
    if let some ref := derivedFacts? then
      ref.set st.derived
    return false
  st.eg.saturate_with caps.iters caps.nodes caps.seconds
  if let some (lhs, rhs, sl, sr) := goalEq? then
    if let some pf ← closeEquality lhs rhs sl sr target st then
      goal.assign pf; return true
  if let some (prop, sprop) := goalProp? then
    if let some pf ← closeProp prop sprop sTrue st then
      goal.assign pf; return true
  for (a, b, hproof, sa, sb) in neqs do
    if let some pf ← closeRefutation a b hproof sa sb target st then
      goal.assign pf; return true
  -- M8: a truth-value clash — egg merged the `True` and `False` classes (e.g. `P = True` from a
  -- fact and `P = False` propagated from `¬P`) — refutes any goal outright.
  if ← st.eg.are_equal sTrue sFalse then
    let expl ← st.eg.explain sTrue sFalse
    let (cur, proof) ← reconstruct (mkConst ``True) expl st.hypProofs (rstate? := some st.rstate)
    if ← isDefEq cur (mkConst ``False) then
      let proofTF ← mkExpectedTypeHint proof (← mkEq (mkConst ``True) (mkConst ``False))
      let falseProof ← mkAppM ``Eq.mp #[proofTF, mkConst ``True.intro]
      let pf ← if ← isDefEq target (mkConst ``False) then mkExpectedTypeHint falseProof target
               else mkExpectedTypeHint (← mkAppOptM ``False.elim #[target, falseProof]) target
      goal.assign pf; return true
  -- M16: dependent-app bridging — the goal prop (or a negated prop's body) matches a
  -- hypothesis up to graph equalities on value arguments and HEq'd dependent arguments.
  if let some (prop, _) := goalProp? then
    if let some pf ← tryDepBridge prop st then
      goal.assign (← mkExpectedTypeHint pf target); return true
  for (a, b, hproof, _, _) in neqs do
    if b.isConstOf ``True then
      if let some pf ← tryDepBridge a st then
        let falseProof := mkApp hproof (← mkEqTrue pf)
        let pf' ← if ← isDefEq target (mkConst ``False) then
            mkExpectedTypeHint falseProof target
          else
            mkExpectedTypeHint (← mkAppOptM ``False.elim #[target, falseProof]) target
        goal.assign pf'; return true
  if round ≥ maxRounds then return (← exitOpen st)
  -- M7c: e-class E-matching — extend this round's search space with egg-*derived*
  -- representative terms (terms that exist only inside the e-graph, e.g. through congruence),
  -- parsed back through the shared atom table's inverse. Parse failures and already-known
  -- terms are dropped.
  -- M15: the e-class/repr machinery (extract + parse + search per round) is the measured
  -- per-goal cost driver; round 0 runs only the cheap path (egg rules + named matching), and
  -- the deep machinery engages when that misses.
  let deep := round ≥ 1
  -- The expensive node-level scans (And/Eq/ord searches, closed-prop decide, beq/decide
  -- mirrors, ctor injectivity) run on the early deep rounds only: their targets appear
  -- within a couple of E-match generations, and re-scanning a grown graph every round is
  -- the measured mathlib heartbeat tax (M15).
  let scanDeep := deep && round ≤ 3
  let (eclassTerms, decideInsts, releveled, decideFailed, parsedLines) ← do
    if !deep then
      pure ((#[] : Array Expr), (#[] : Array MatchInst), st.releveled, st.decideFailed,
        st.parsedLines)
    else do
    let reprs ← st.eg.class_reprs
    let mut extra : Array Expr := #[]
    let mut dins : Array MatchInst := #[]
    let mut cache := st.releveled
    let mut failed := st.decideFailed
    let mut lineCache := st.parsedLines
    for line in reprs.splitOn "\n" do
      if line.isEmpty then continue
      let e0? ← match lineCache[line]? with
        | some r => pure r
        | none => do
          let r := parseClassRepr? st.rstate line
          -- Cache successes only: a line unparseable now can become parseable when a later
          -- round interns new atoms into the inverse table.
          if r.isSome then lineCache := lineCache.insert line r
          pure r
      if let some e0 := e0? then
        unless e0.isApp do continue   -- everything below needs an app; skip the typecheck
        -- Reprs repeat round over round; both the relevel-check and a *failed* ground
        -- decision are cached across rounds (a failed decide re-ran every round before).
        let e? ← match cache[e0]? with
          | some r => pure r
          | none => do
            let r ← relevelChecked e0
            cache := cache.insert e0 r
            pure r
        let some e := e? | continue
        -- Marker-containing candidates STAY in the match space (the v36 lesson: proof-atom
        -- candidates are matched against; only *builder* passes reject them).
        if !st.known.contains e then extra := extra.push e
        -- M11 **ground decision**: a class representative that is a *closed* decidable
        -- proposition decides outright (`0 ≤ 0` after `countP_nil`/`length_nil` land
        -- in-graph collapses to `True`), closing goals through the prop path.
        if !e.hasFVar && !st.seen.contains e && !failed.contains e then
          let sizeBefore := dins.size
          -- Closed *arithmetic terms* evaluate (`3327 % 65536` is graph-internal; no rule
          -- computes it): whnf to a literal and assert the rfl-backed equality.
          let isNatTy ← try pure ((← inferType e).isConstOf ``Nat) catch _ => pure false
          if isNatTy then
            -- A heartbeat blowup here is a *runtime* exception plain `catch` skips — it
            -- would kill the whole goal. Give the eval its own small budget and swallow it.
            let hb ← IO.getNumHeartbeats
            let v? ← tryCatchRuntimeEx
              (withTheReader Core.Context (fun ctx => {
                  ctx with
                  maxHeartbeats := 20000 * 1000
                  initHeartbeats := hb }) do
                try
                  let v ← whnf e
                  -- Accept any literal-valued whnf: raw literals, `OfNat.ofNat n` wrappers,
                  -- and small `Nat.succ`-towers (`T.ctorIdx (con1 5)` whnfs to the *elaborated*
                  -- numeral, not a raw literal).
                  let lit? : Option Nat :=
                    if let some n := v.rawNatLit? then some n
                    else if v.isAppOfArity ``OfNat.ofNat 3 then v.getAppArgs[1]!.rawNatLit?
                    else if v.isConstOf ``Nat.zero then some 0
                    else none
                  match lit? with
                  | some n =>
                    let v' := mkRawNatLit n
                    if v' != e then pure (some v') else pure none
                  | none => pure none
                catch _ => pure none)
              (fun _ => pure none)
            if let some v := v? then
              let veq ← mkEq e v
              let pf ← mkExpectedTypeHint (← mkEqRefl e) veq
              dins := dins.push { lhs := e, rhs := v, eqProof := pf }
          if ← (try isProp e catch _ => pure false) then
            let pos? ← try
              let pf ← mkDecideProof e
              Meta.check pf
              pure (some pf)
            catch _ => pure none
            match pos? with
            | some pf =>
              dins := dins.push { lhs := e, rhs := mkConst ``True, eqProof := ← mkEqTrue pf,
                                  fact? := some (e, pf) }
            | none =>
              let neg? ← try
                let pf ← mkDecideProof (mkNot e)
                Meta.check pf
                pure (some pf)
              catch _ => pure none
              if let some pf := neg? then
                dins := dins.push { lhs := e, rhs := mkConst ``False,
                                    eqProof := ← mkAppM ``eq_false #[pf] }
          if dins.size == sizeBefore then failed := failed.insert e
    pure (extra, dins, cache, failed, lineCache)
  let st := { st with releveled, decideFailed, parsedLines }
  let eqProver := st.eqProver
  -- M9 downward `∧`-propagation (grind's `∧` propagator): a known conjunction egg has proven
  -- `= True` yields its components as facts (`of_eq_true` + `And.left/right`).
  let mut propInsts : Array MatchInst := #[]
  let mut andCands : Array Expr := #[]
  for sub in (if scanDeep then st.known else #[]) do
    if sub.isAppOfArity ``And 2 then andCands := andCands.push sub
  -- Conjunctions that exist only *inside* the e-graph (e.g. produced by `Bool.and_eq_true`
  -- rewriting a seeded fact) are found by egg's own pattern search and rebuilt from the
  -- matched classes' representatives.
  let andLines ← if scanDeep then st.eg.search_pattern "(And ?v0 ?v1)" else pure ""
  for line in andLines.splitOn "\n" do
    if line.isEmpty then continue
    -- Fields come in egg's sorted-`Var` order — key by the variable *name* (`?v0` is the
    -- left conjunct), or the reassembled `And` has its children swapped and misses the node.
    let mut A? : Option Expr := none
    let mut B? : Option Expr := none
    for f in line.splitOn "\t" do
      if f.startsWith "#" then continue   -- the matched e-class id (unused here)
      let toks := f.splitOn " "
      let v :: rest := toks | continue
      let e? ← match parseClassRepr? st.rstate (" ".intercalate rest) with
        | some e => relevelChecked e
        | none => pure none
      if v == "?v0" then A? := e? else if v == "?v1" then B? := e?
    if let (some A, some B) := (A?, B?) then
      if hasProofMarker A || hasProofMarker B then continue
      if (← try isProp A catch _ => pure false) then
        andCands := andCands.push (mkApp2 (mkConst ``And) A B)
  -- Equality *props* proven `= True` in-graph (e.g. `beq_iff_eq` rewriting `(as == bs) = true`
  -- to `as = bs` inside the `True` class) become ground merges: search `Eq`-e-nodes, rebuild
  -- the prop, and let the fact?-equality handler assert `l ⇝ r`.
  let eqLines ← if scanDeep then st.eg.search_pattern "(Eq ?v0 ?v1 ?v2)" else pure ""
  for line in eqLines.splitOn "\n" do
    if line.isEmpty then continue
    let mut a? : Option Expr := none
    let mut b? : Option Expr := none
    for f in line.splitOn "\t" do
      if f.startsWith "#" then continue
      let toks := f.splitOn " "
      let v :: rest := toks | continue
      let e? ← match parseClassRepr? st.rstate (" ".intercalate rest) with
        | some e => relevelChecked e
        | none => pure none
      if v == "?v1" then a? := e? else if v == "?v2" then b? := e?
    if let (some a, some b) := (a?, b?) then
      if hasProofMarker a || hasProofMarker b then continue
      let prop? ← try pure (some (← mkEq a b)) catch _ => pure none
      if let some prop := prop? then
        if !st.seen.contains prop then
          if let some pfEq ← eqProver prop (mkConst ``True) then
            let pf ← try pure (some (← mkAppM ``of_eq_true #[pfEq])) catch _ => pure none
            if let some pf := pf then
              propInsts := propInsts.push
                { lhs := prop, rhs := mkConst ``True, eqProof := pfEq, fact? := some (prop, pf) }
          else if a.isConstOf ``Bool.true || a.isConstOf ``Bool.false
              || b.isConstOf ``Bool.true || b.isConstOf ``Bool.false then
            -- **Bool exhaustion** (grind's Bool propagator): an equality-with-a-literal prop
            -- proven *False* in-graph flips to the other literal — `(x = false) ~ False`
            -- (e.g. through `x = false ↔ q`, `¬q`) yields the ground merge `x = true` via
            -- `Or.resolve` on `Bool.eq_false_or_eq_true`.
            if let some pfF ← eqProver prop (mkConst ``False) then
              let inst? ← try
                let hne ← mkAppM ``of_eq_false #[pfF]     -- ¬(a = b)
                let (x, lit, hneX) ←
                  if b.isConstOf ``Bool.true || b.isConstOf ``Bool.false then
                    pure (a, b, hne)
                  else do
                    -- literal on the left: reorient `¬(lit = x)` to `¬(x = lit)`
                    let hne' ← withLocalDeclD `h (← mkEq b a) fun h => do
                      mkLambdaFVars #[h] (mkApp hne (← mkEqSymm h))
                    pure (b, a, hne')
                  let exh ← mkAppM ``Bool.eq_false_or_eq_true #[x]
                  let pfX ← if lit.isConstOf ``Bool.false then
                      mkAppM ``Or.resolve_right #[exh, hneX]   -- : x = true
                    else
                      mkAppM ``Or.resolve_left #[exh, hneX]    -- : x = false
                  let eqProp ← inferType pfX
                  pure (some (eqProp, pfX))
              catch _ => pure none
              if let some (eqProp, pfX) := inst? then
                if !st.seen.contains eqProp then
                  propInsts := propInsts.push
                    { lhs := eqProp, rhs := mkConst ``True, eqProof := ← mkEqTrue pfX,
                      fact? := some (eqProp, pfX) }
          else
            -- **Eq-prop refuted by a known disequality** (grind's diseq propagation into the
            -- prop layer): sides equal (in-graph) to the two ends of a `≠` fact make the
            -- prop `False` — `f (as = bs)` with `as ~ []`, `bs ~ b :: bs'` merges with
            -- `f False`.
            let mut done := false
            for (x, y, hproof, _, _) in neqs do
              if done then break
              for (x', y', flip) in #[(x, y, false), (y, x, true)] do
                if done then continue
                let pf? ← do
                  let some pxa ← eqProver x' a | pure none
                  let some pyb ← eqProver y' b | pure none
                  try
                    withLocalDeclD `h prop fun h => do
                      -- x = y := (x = a).trans (h : a = b) |>.trans (b = y)
                      let exy ← mkEqTrans (← mkEqTrans pxa h) (← mkEqSymm pyb)
                      let exy ← if flip then mkEqSymm exy else pure exy
                      pure (some (← mkLambdaFVars #[h] (mkApp hproof exy)))
                  catch _ => pure none
                if let some pf := pf? then
                  done := true
                  let pfEqF ← try pure (some (← mkAppM ``eq_false #[pf])) catch _ => pure none
                  if let some pfEqF := pfEqF then
                    if !st.seen.contains prop then
                      propInsts := propInsts.push
                        { lhs := prop, rhs := mkConst ``False, eqProof := pfEqF }
  let mut decideFailedExtra : Array Expr := #[]
  -- **Ord e-nodes with ground sides** (grind's arith propagation into the truth layer): a
  -- seeded ord fact's class repr is `True`, so repr-level ground decision never sees the
  -- closed form (`6 ≤ ctorIdx (double n)` with `ctorIdx ~ 0`). Search the ord nodes,
  -- rebuild from child reprs, decide, and assert — congruence merges the rebuilt prop with
  -- the original node, closing through the True~False clash.
  -- Dynamic prop-head patterns: every const-headed Prop among the known terms contributes a
  -- node search (`(LE.le ?…)`, `(Nat.hasNotBit ?…)`, …) — a seeded fact's class repr is
  -- `True`, so only node-level search sees the congruence-closed ground variants.
  let mut propHeads : Std.HashMap Name Nat := {}
  if scanDeep then
    for sub in st.known do
      if sub.isApp && sub.getAppNumArgs ≤ 6 then
        if let .const n _ := sub.getAppFn then
          if ← (try isProp sub catch _ => pure false) then
            propHeads := propHeads.insert n sub.getAppNumArgs
  for (hd, arity) in propHeads.toList do
    let pat := "(" ++ symOfName hd ++ " " ++
      " ".intercalate ((List.range arity).map fun i => s!"?v{i}") ++ ")"
    let lines ← if scanDeep then st.eg.search_pattern pat else pure ""
    for line in lines.splitOn "\n" do
      if line.isEmpty then continue
      let mut vals : Std.HashMap String Expr := {}
      for f in line.splitOn "\t" do
        if f.startsWith "#" then continue
        let toks := f.splitOn " "
        let v :: rest := toks | continue
        if let some e0 := parseClassRepr? st.rstate (" ".intercalate rest) then
          if let some e ← relevelChecked e0 then
            vals := vals.insert v e
      let args? : Option (Array Expr) := Id.run do
        let mut out : Array Expr := #[]
        for i in [0:arity] do
          let some v := vals[s!"?v{i}"]? | return none
          out := out.push v
        return some out
      let some args := args? | continue
      if args.any (fun a => a.hasFVar || a.hasExprMVar || hasProofMarker a) then continue
      let prop? ← try
        let p := mkAppN (← mkConstWithFreshMVarLevels hd) args
        relevelChecked p
      catch _ => pure none
      let some prop := prop? | continue
      unless ← (try isProp prop catch _ => pure false) do continue
      if st.seen.contains prop || st.decideFailed.contains prop then continue
      let cached? ← match st.decideCache with
        | some r => pure (some ((← r.get)[prop]?))
        | none => pure none
      let dec? ← match cached? with
        | some (some d) => pure d
        | _ => do
          let hb ← IO.getNumHeartbeats
          let d ← tryCatchRuntimeEx
            (withTheReader Core.Context (fun ctx => {
                ctx with maxHeartbeats := 20000 * 1000, initHeartbeats := hb }) do
              try
                let pf ← mkDecideProof prop
                Meta.check pf
                pure (some (true, pf))
              catch _ =>
              try
                let pf ← mkDecideProof (mkNot prop)
                Meta.check pf
                pure (some (false, pf))
              catch _ =>
              -- whnf-unfold fallback (props without Decidable instances, e.g. `Nat.hasNotBit`).
              (do
                let u ← whnf prop
                if u == prop then pure none else
                try
                  let pf ← mkDecideProof u
                  Meta.check pf
                  pure (some (true, ← mkExpectedTypeHint pf prop))
                catch _ =>
                try
                  let pf ← mkDecideProof (mkNot u)
                  Meta.check pf
                  pure (some (false, ← mkExpectedTypeHint pf (mkNot prop)))
                catch _ => pure none)
              <|> pure none)
            (fun _ => pure none)
          if let some r := st.decideCache then r.modify (·.insert prop d)
          pure d
      match dec? with
      | some (true, pf) =>
        propInsts := propInsts.push {
          lhs := prop
          rhs := mkConst ``True
          eqProof := ← mkEqTrue pf
          fact? := some (prop, pf) }
      | some (false, pf) =>
        propInsts := propInsts.push {
          lhs := prop
          rhs := mkConst ``False
          eqProof := ← mkAppM ``eq_false #[pf] }
      | none => decideFailedExtra := decideFailedExtra.push prop
  -- Closed props among the known terms: a seeded fact's class repr is `True`, hiding the
  -- prop from repr-level ground decision (`Nat.hasNotBit 1 0` seeded as a hypothesis).
  -- Decide them directly; a False verdict clashes with the seeded True.
  for sub in (if scanDeep then st.known else #[]) do
    if sub.isApp && !sub.hasFVar && !sub.hasExprMVar && !st.seen.contains sub
        && !st.decideFailed.contains sub then
      if ← (try isProp sub catch _ => pure false) then
        let cached? ← match st.decideCache with
          | some r => pure (some ((← r.get)[sub]?))
          | none => pure none
        let dec? ← match cached? with
          | some (some d) => pure d
          | _ => do
            let hb ← IO.getNumHeartbeats
            let d ← tryCatchRuntimeEx
              (withTheReader Core.Context (fun ctx => {
                  ctx with maxHeartbeats := 20000 * 1000, initHeartbeats := hb }) do
                -- Direct decide; on instance-synthesis failure, whnf-unfold the prop (e.g.
                -- `Nat.hasNotBit`, no Decidable instance, unfolds to a decidable `≠`) and
                -- decide the unfolded form — a definitional-equality hint carries it back.
                try
                  let pf ← mkDecideProof sub
                  Meta.check pf
                  pure (some (true, pf))
                catch _ =>
                try
                  let pf ← mkDecideProof (mkNot sub)
                  Meta.check pf
                  pure (some (false, pf))
                catch _ =>
                (do
                  let u ← whnf sub
                  if u == sub then pure none else
                  try
                    let pf ← mkDecideProof u
                    Meta.check pf
                    pure (some (true, ← mkExpectedTypeHint pf sub))
                  catch _ =>
                  try
                    let pf ← mkDecideProof (mkNot u)
                    Meta.check pf
                    pure (some (false, ← mkExpectedTypeHint pf (mkNot sub)))
                  catch _ => pure none)
                <|> pure none)
              (fun _ => pure none)
            if let some r := st.decideCache then r.modify (·.insert sub d)
            pure d
        match dec? with
        | some (true, pf) =>
          propInsts := propInsts.push {
            lhs := sub
            rhs := mkConst ``True
            eqProof := ← mkEqTrue pf
            fact? := some (sub, pf) }
        | some (false, pf) =>
          propInsts := propInsts.push {
            lhs := sub
            rhs := mkConst ``False
            eqProof := ← mkAppM ``eq_false #[pf] }
        | none => decideFailedExtra := decideFailedExtra.push sub
  -- `==` mirror of refuted equality props: a known `a == b` whose `a = b` is `False`
  -- in-graph collapses to the *term* `false` (`beq_eq_false_iff_ne` under `LawfulBEq`), so
  -- congruence sees `f (a == b) ~ f false`.
  for sub in (if scanDeep then st.known ++ eclassTerms else #[]) do
    if hasProofMarker sub then continue
    if sub.isAppOfArity ``BEq.beq 4 then
      let a := sub.getAppArgs[2]!
      let b := sub.getAppArgs[3]!
      let prop? ← try pure (some (← mkEq a b)) catch _ => pure none
      if let some prop := prop? then
        if let some pfF ← eqProver prop (mkConst ``False) then
          let inst? ← try
            let hne ← mkAppM ``of_eq_false #[pfF]
            let iff ← mkAppOptM ``beq_eq_false_iff_ne #[none, none, none, some a, some b]
            let pfBeq ← mkAppM ``Iff.mpr #[iff, hne]
            let some (_, l, r) := (← inferType pfBeq).eq? | pure none
            pure (some ({ lhs := l, rhs := r, eqProof := pfBeq } : MatchInst))
          catch _ => pure none
          if let some inst := inst? then propInsts := propInsts.push inst
        -- Reverse, true direction: a term-level `a == b ~ true` merge (e.g. via constructor
        -- injectivity) yields the propositional equality (`eq_of_beq` under `LawfulBEq`).
        else if let some pfT ← eqProver sub (mkConst ``Bool.true) then
          let inst? ← try
            let hp ← mkAppM ``eq_of_beq #[pfT]
            let eqTy ← inferType hp
            pure (some ({ lhs := eqTy, rhs := mkConst ``True, eqProof := ← mkEqTrue hp,
                          fact? := some (eqTy, hp) } : MatchInst))
          catch _ => pure none
          if let some inst := inst? then propInsts := propInsts.push inst
    -- **Not-inversion** (term level): `!x ~ false` settles `x = true` and `!x ~ true`
    -- settles `x = false` (`Bool.not_eq_false'/not_eq_true'` casts) — pair injectivity
    -- delivers the literal merge on the `!x` side, congruence needs it on `x`.
    if sub.isAppOfArity ``Bool.not 1 then
      let x := sub.appArg!
      let mkInv (lit : Expr) (lem : Name) : MetaM (Option MatchInst) := do
        let some pf ← eqProver sub lit | return none
        try
          let cast ← mkAppM lem #[x]
          let hp ← mkAppM ``Eq.mp #[cast, pf]
          let some (_, l, r) := (← inferType hp).eq? | return none
          return some { lhs := l, rhs := r, eqProof := hp }
        catch _ => return none
      if let some inst ← mkInv (mkConst ``Bool.false) ``Bool.not_eq_false' then
        propInsts := propInsts.push inst
      if let some inst ← mkInv (mkConst ``Bool.true) ``Bool.not_eq_true' then
        propInsts := propInsts.push inst
    -- `^^` mirror: `a ^^ b ~ false` settles `a = b` (`bne_eq_false_iff_eq`-style for xor:
    -- `Bool.xor` is `bne` on `Bool`).
    if sub.isAppOfArity ``Bool.xor 2 || sub.isAppOfArity ``bne 4 then
      let n := sub.getAppNumArgs
      let a := sub.getAppArgs[n-2]!
      let b := sub.getAppArgs[n-1]!
      if let some pf ← eqProver sub (mkConst ``Bool.false) then
        let inst? ← try
          let hp ←
            if sub.isAppOfArity ``Bool.xor 2 then
              -- x ^^ y = false ↔ x = y: cases-free via `Bool.xor_eq_false_iff`? build by
              -- decide-free route: (bne_eq_false_iff_eq).mp needs BEq — Bool has LawfulBEq;
              -- xor on Bool is bne up to defeq, so cast through it.
              mkAppM ``Iff.mp #[← mkAppOptM ``bne_eq_false_iff_eq
                #[none, none, none, some a, some b], pf]
            else
              mkAppM ``Iff.mp #[← mkAppOptM ``bne_eq_false_iff_eq
                #[none, none, none, some a, some b], pf]
          let some (_, l, r) := (← inferType hp).eq? | pure none
          pure (some ({ lhs := l, rhs := r, eqProof := hp,
                        fact? := some (← inferType hp, hp) } : MatchInst))
        catch _ => pure none
        if let some inst := inst? then propInsts := propInsts.push inst
    -- Same for `decide p` terms (grind's normalizer canonicalizes `==` to `decide (a = b)`):
    -- a decide whose prop is settled in-graph collapses to the literal.
    if sub.isAppOfArity ``decide 2 then
      let p := sub.getAppArgs[0]!
      let instD := sub.getAppArgs[1]!
      let mk (lit : Name) (lem : Name) (ofLem : Name) (pfSide : Expr) : MetaM (Option MatchInst) := do
        try
          let hp ← mkAppM ofLem #[pfSide]
          let pfD ← mkAppOptM lem #[some p, some instD, some hp]
          let some (_, l, r) := (← inferType pfD).eq? | pure none
          let _ := lit
          pure (some ({ lhs := l, rhs := r, eqProof := pfD } : MatchInst))
        catch _ => pure none
      if let some pfF ← eqProver p (mkConst ``False) then
        if let some inst ← mk `false ``decide_eq_false ``of_eq_false pfF then
          propInsts := propInsts.push inst
      else if let some pfT ← eqProver p (mkConst ``True) then
        if let some inst ← mk `true ``decide_eq_true ``of_eq_true pfT then
          propInsts := propInsts.push inst
      -- Reverse direction: a *term-level* merge `decide p ~ true/false` (e.g. via pair
      -- injectivity) settles the prop.
      else if let some pfT ← eqProver sub (mkConst ``Bool.true) then
        let inst? ← try
          let hp ← mkAppM ``of_decide_eq_true #[pfT]
          pure (some ({ lhs := p, rhs := mkConst ``True, eqProof := ← mkEqTrue hp,
                        fact? := some (p, hp) } : MatchInst))
        catch _ => pure none
        if let some inst := inst? then propInsts := propInsts.push inst
      else if let some pfF ← eqProver sub (mkConst ``Bool.false) then
        let inst? ← try
          let hnp ← mkAppM ``of_decide_eq_false #[pfF]
          pure (some ({ lhs := p, rhs := mkConst ``False,
                        eqProof := ← mkAppM ``eq_false #[hnp] } : MatchInst))
        catch _ => pure none
        if let some inst := inst? then propInsts := propInsts.push inst
  for sub in andCands do
    if sub.isAppOfArity ``And 2 && !st.seen.contains sub then
      if let some pfEq ← eqProver sub (mkConst ``True) then
        let pfAB ← mkAppM ``of_eq_true #[pfEq]
        let A := sub.appFn!.appArg!
        let B := sub.appArg!
        let pfA ← mkAppM ``And.left #[pfAB]
        let pfB ← mkAppM ``And.right #[pfAB]
        propInsts := propInsts.push { lhs := sub, rhs := mkConst ``True, eqProof := pfEq }
        propInsts := propInsts.push
          { lhs := A, rhs := mkConst ``True, eqProof := ← mkEqTrue pfA, fact? := some (A, pfA) }
        propInsts := propInsts.push
          { lhs := B, rhs := mkConst ``True, eqProof := ← mkEqTrue pfB, fact? := some (B, pfB) }
  let mut st := st
  -- M9 injectivity (grind's `@[grind inj]` propagator): for each injective `f`, matches of
  -- `f ?x` that egg has *merged into one e-class* yield `x₁ = x₂`, justified by the inj
  -- theorem applied to the reconstructed `f x₁ = f x₂` proof.
  let mut injInsts : Array MatchInst := #[]
  let mut injSources : Array Expr := #[]
  let env ← getEnv
  let injThms := if deep then (Lean.Meta.Grind.grindExt.getState env).inj else {}
  for origin in injThms.getOrigins do
    for thm in injThms.find origin do
      match thm.proof with
      | .const n _ => injSources := injSources.push (← mkConstWithFreshMVarLevels n)
      | pf => injSources := injSources.push pf
  -- Local `Injective f` hypotheses are inj sources too (M10) — grind internalizes them the
  -- same way.
  for ldecl in ← getLCtx do
    unless ldecl.isImplementationDetail do
      if (← instantiateMVars ldecl.type).isAppOfArity ``Function.Injective 3 then
        injSources := injSources.push ldecl.toExpr
  for injPf in injSources do
      -- Read `f` off the *un-telescoped* statement — `Function.Injective` is reducible, so a
      -- metatelescope would unfold it to `∀ a b, f a = f b → a = b` and `appArg!` would grab
      -- garbage. Only plain `Injective f` statements are taken (∀-quantified ones deferred).
      let injTy ← instantiateMVars (← inferType injPf)
      unless injTy.isAppOfArity ``Function.Injective 3 do continue
      let f := injTy.appArg!
      unless f.isConst || f.isApp || f.isFVar do continue
      -- Reify `f ?x` as a search pattern over the shared table.
      let fs ← try
        let ((sf, _), rstate') ← ReifyM.run (do
          pure (← Egrind.reify f, ())) st.rstate
        st := { st with rstate := rstate' }
        pure (some sf.render)
      catch _ => pure none
      let some rendered := fs | continue
      -- `f`'s reified form is an atom (`myf`) or an n-ary app (`(g c0)`); the application
      -- `f ?x` extends it by one child either way.
      let pat := if rendered.startsWith "(" then
          rendered.dropRight 1 ++ " ?v0)"
        else s!"({rendered} ?v0)"
      -- Group matches by e-class; distinct argument representatives in one class are equal.
      let mut byClass : Std.HashMap String (Array Expr) := {}
      for line in (← st.eg.search_pattern pat).splitOn "\n" do
        if line.isEmpty then continue
        let fields := line.splitOn "\t"
        let cls :: rest := fields | continue
        unless cls.startsWith "#" do continue
        for fld in rest do
          let toks := fld.splitOn " "
          let v :: sexpToks := toks | continue
          unless v == "?v0" do continue
          if let some e0 := parseClassRepr? st.rstate (" ".intercalate sexpToks) then
            if let some e ← relevelChecked e0 then
              byClass := byClass.insert cls ((byClass.getD cls #[]).push e)
      for (_, args) in byClass.toList do
        if args.size ≥ 2 then
          for j in [1:args.size] do
            let a := args[0]!
            let b := args[j]!
            if a == b then continue
            let inst? ← try
              let fa := mkApp f a
              let fb := mkApp f b
              match ← eqProver fa fb with
              | none => pure none
              | some pfEq =>
                -- `Injective f → f a = f b → a = b`; discharge the theorem's own binders.
                let pf ← mkAppM' injPf #[pfEq]
                pure (some ({ lhs := a, rhs := b, eqProof := pf } : MatchInst))
            catch _ => pure none
            if let some inst := inst? then injInsts := injInsts.push inst
  -- **AC-exchange** (grind's in-egraph AC): pairs of same-operator known terms the AC
  -- solver proves equal become ground merges, so congruence sees through wrappers —
  -- `f (f ((c∘a)∘(b∘u)∘c))` needs the ∘-subterms merged, which no top-level AC goal covers.
  let mut acInsts : Array MatchInst := #[]
  -- First deep round only, and never for arithmetic heads (the integer/ring solvers own
  -- those; pairing every `*`-app in a mathlib file invoked the AC solver quadratically —
  -- the v8 mathlib regression).
  if deep && round == 1 then
    let mut acGroups : Std.HashMap Expr (Array Expr) := {}
    for sub in st.known do
      if sub.isApp && sub.getAppNumArgs == 2 then
        let fn := sub.getAppFn
        if fn.isConst || fn.isFVar then
          acGroups := acGroups.insert fn ((acGroups.getD fn #[]).push sub)
    for (fn, terms) in acGroups.toList do
      -- Only operators with an `Std.Associative` instance (cheap prefilter — the solver
      -- would check anyway, at higher cost).
      let assoc ← try
        match ← trySynthInstance (← mkAppM ``Std.Associative #[fn]) with
        | .some _ => pure true
        | _ => pure false
      catch _ => pure false
      unless assoc do continue
      let terms := terms[0:6].toArray
      for i in [0:terms.size] do
        for j in [i+1:terms.size] do
          let a := terms[i]!
          let b := terms[j]!
          if a == b then continue
          -- Skip pairs egg already merged.
          let already ← try
            let ((sa, sb), _) ← ReifyM.run (do pure (← Egrind.reify a, ← Egrind.reify b)) st.rstate
            st.eg.are_equal sa sb
          catch _ => pure true
          if already then continue
          let some acProver := acProver? | continue
          let pf? ← try acProver a b catch _ => pure none
          if let some pf := pf? then
            acInsts := acInsts.push { lhs := a, rhs := b, eqProof := pf }
  -- **Constructor injectivity** (grind's core upward propagator): same-ctor terms merged
  -- in-graph yield componentwise merges (`(a==b, c) ~ (true, true)` ⇒ `a==b ~ true`,
  -- `c ~ true`), proved by casting the merge along the ctor's `injEq` equation and
  -- splitting the conjunction.
  if scanDeep then
    let mut groups : Std.HashMap Name (Array Expr) := {}
    for sub in st.known ++ eclassTerms do
      if hasProofMarker sub then continue
      if let .const h _ := sub.getAppFn then
        if let some (.ctorInfo ci) := env.find? h then
          if sub.getAppNumArgs == ci.numParams + ci.numFields && ci.numFields > 0 then
            groups := groups.insert h ((groups.getD h #[]).push sub)
    for (h, terms) in groups.toList do
      let terms := terms[0:8].toArray
      for i in [0:terms.size] do
        for j in [i+1:terms.size] do
          let a := terms[i]!
          let b := terms[j]!
          if a == b then continue
          let injEqName := h ++ `injEq
          unless env.contains injEqName do continue
          if let some pf ← eqProver a b then
            let comps? ← try
              let ie ← mkConstWithFreshMVarLevels injEqName
              let (mvs, _, ieBody) ← forallMetaTelescope (← inferType ie)
              let go : MetaM (Option (Array (Expr × Expr))) := do
                pure none
              match ieBody.eq? with
              | none => pure none
              | some (_, outerL, _) =>
              if !(← isDefEq outerL (← mkEq a b)) then pure none else do
              let _ := go
              let mut conjPf ← mkAppM ``Eq.mp #[← instantiateMVars (mkAppN ie mvs), pf]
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
            if let some comps := comps? then
              for (cty, cpf) in comps do
                if let some (_, cl, cr) := cty.eq? then
                  if cl != cr && !st.seen.contains cty then
                    injInsts := injInsts.push { lhs := cl, rhs := cr, eqProof := cpf }
  unless injInsts.isEmpty do
    trace[Egrind] "injectivity: {injInsts.size} derived equalit(ies)"
  -- One Lean E-match round: fresh ground instances, each with a real proof.
  let mut insts ← ematchRound st.lemmas st.stored (st.known ++ eclassTerms) st.derived (some eqProver)
  insts := insts ++ injInsts ++ acInsts ++ propInsts ++ decideInsts
  -- M7c: e-class E-matching (egg `Pattern::search`) for the conditional-equational sources.
  let mut eclassSources : Array MatchSource := #[]
  for thm in st.lemmas do eclassSources := eclassSources.push (← MatchSource.ofName thm)
  eclassSources := eclassSources ++ (← gatherHypSources)
  -- Stored DB theorems with **prop conclusions** (premiseless ∀-facts like `prefix_append`)
  -- join the e-class sources: their matching instance may exist only in-graph (the
  -- assoc-variant node), invisible to term-level conclusion matching.
  for thm in st.stored do
    let src? ← try
      let proof ← match thm.proof with
        | .const n _ => mkConstWithFreshMVarLevels n
        | p => do
          let us ← thm.levelParams.toList.mapM fun _ => mkFreshLevelMVar
          pure (p.instantiateLevelParams thm.levelParams.toList us)
      let ty ← inferType proof
      let isPropConcl ← forallTelescope ty fun _ body =>
        pure (!body.eq?.isSome && !body.iff?.isSome && body.isApp) <&&> Meta.isProp body
      if isPropConcl then pure (some ({ pf := proof, ty } : MatchSource)) else pure none
    catch _ => pure none
    if let some src := src? then eclassSources := eclassSources.push src
  for src in (if deep then eclassSources else #[]) do
    let (is, rstate') ← ematchEclass src st.eg st.rstate st.derived (some eqProver)
    st := { st with rstate := rstate' }
    insts := insts ++ is
  let mut newAny := false
  for inst in insts do
    if st.count ≥ st.maxInstances then break   -- grind's `(instances := n)` budget (M10)
    if st.seen.contains inst.lhs then continue
    st := { st with seen := st.seen.insert inst.lhs, count := st.count + 1 }
    newAny := true
    let nm := s!"inst{st.count}"
    let (sl, st1) ← st.reify inst.lhs; st := st1
    let (sr, st2) ← st.reify inst.rhs; st := st2
    st.eg.add sl; st.eg.add sr; st.eg.assert nm sl sr
    st := { st with
      hypProofs := st.hypProofs.insert nm inst.eqProof
      known := (st.known.push inst.lhs).push inst.rhs }
    if let some fact := inst.fact? then
      st := { st with derived := st.derived.push fact }
      -- An *equality* fact also lands as a ground rewrite — `a = true` derived from a
      -- conjunction must merge `a`'s and `true`'s e-classes for congruence to see it.
      if let some (_, fa, fb) := fact.1.eq? then
        st := { st with count := st.count + 1 }
        let nmf := s!"inst{st.count}"
        let (sfa, st1) ← st.reify fa; st := st1
        let (sfb, st2) ← st.reify fb; st := st2
        st.eg.add sfa; st.eg.add sfb; st.eg.assert nmf sfa sfb
        st := { st with hypProofs := st.hypProofs.insert nmf fact.2 }
    else if derivedFacts?.isSome then
      -- M8 **equality-instance export**: a plain equality instance (no propositional `fact?`) is
      -- also handed to the theory solvers via `st.derived` — a derived symmetry `PP … = PP …` an
      -- `ih` produced feeds the ring/module solver as a hypothesis (`grind_issue_9125`, `grind_9477`,
      -- `grind_ite_parent`, `grind_list_issue`). Only in **export mode** (`derivedFacts?` set, i.e.
      -- refutation) — populating `st.derived` unconditionally would flood the E-match triggers and
      -- perturb equality-goal saturation. Gated off arithmetic carriers (the integer solvers get
      -- those through their own channels) and mvar-carrying proofs (an unassigned proof poisons the
      -- later `assert`).
      let arithSide ← do
        let ty ← try inferType inst.lhs catch _ => pure (mkConst ``Unit)
        pure (ty.isConstOf ``Nat || ty.isConstOf ``Int)
      unless arithSide || inst.eqProof.hasExprMVar do
        let eqTy ← mkEq inst.lhs inst.rhs
        st := { st with derived := st.derived.push (eqTy, inst.eqProof) }
  -- A cheap (round-0) miss engages the deep machinery before giving up; a deep-round miss
  -- is the real fixpoint.
  if !newAny && deep then return (← exitOpen st)
  st := { st with
    decideFailed := decideFailedExtra.foldl (fun s e => s.insert e) st.decideFailed }
  let stNext ← st.refreshRules
  satLoop goal target goalEq? goalProp? sTrue sFalse neqs maxRounds caps stNext (round + 1)
    graphConds? derivedEqs? derivedFacts? goalAliases? acProver?

/-- Close `goal` directly (equality or refutation) by saturating the incremental e-graph with
grind's equational rules and in-loop conditional/forward E-matching. Assigns the goal and returns
`true` on success. -/
def trySaturateClose (goal : MVarId) (maxRounds : Nat := 8) (caps : EggCaps := {})
    (onlyLocal : Bool := false) (extras : List Name := []) (erased : NameSet := {})
    (maxInstances : Nat := 1000) (graphConds? : Option (IO.Ref (Array Expr)) := none)
    (derivedEqs? : Option (IO.Ref (Array (Expr × Expr × Expr))) := none)
    (derivedFacts? : Option (IO.Ref (Array (Expr × Expr))) := none)
    (goalAliases? : Option (IO.Ref (Array Expr)) := none)
    (acProver? : Option (Expr → Expr → MetaM (Option Expr)) := none)
    (decideCache : Option (IO.Ref (Std.HashMap Expr (Option (Bool × Expr)))) := none) :
    MetaM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let facts ← gatherLocalFacts
  -- M9 constructor distinctness: `noConfusion` disequalities between differently-headed
  -- constructor terms in the goal/context (`true ≠ false`, `[] ≠ x :: xs`) — the refutation
  -- shape when hypotheses/derived facts merge them in egg.
  let facts ← do
    let mut space : Array Expr := #[target]
    for ldecl in ← getLCtx do
      unless ldecl.isImplementationDetail do
        space := space.push (← instantiateMVars ldecl.type)
    -- Seed the nullary sibling constructors (`@List.nil β` for a `_ :: _` in scope) so the
    -- `nil ≠ cons` clash is armed even when the nil side surfaces only as an E-matched rule RHS
    -- (`map f [] = []`) — the saturation-derived constructor the goal/hypothesis space misses.
    space := space ++ (← nullaryCtorSiblings space)
    let extra ← ctorDistinctNeqs space
    -- **Bool not-fixpoint** disequalities: for every `!b` in the space, `!b ≠ b` (via
    -- `Bool.eq_not_self : b = !b ↔ False`) — merging `!a ~ a` (e.g. `!a = c`, `c = a`)
    -- refutes outright, grind's Bool propagator behavior.
    let mut notNeqs : Array (Expr × Expr × Expr) := #[]
    for sub in collectSubterms space do
      if sub.isAppOfArity ``Bool.not 1 then
        let b := sub.appArg!
        let pf? ← try
          let pf ← withLocalDeclD `h (← mkEq sub b) fun h => do
            let iff ← mkAppM ``Bool.eq_not_self #[b]
            mkLambdaFVars #[h] (← mkAppM ``Iff.mp #[iff, ← mkEqSymm h])
          pure (some pf)
        catch _ => pure none
        if let some pf := pf? then notNeqs := notNeqs.push (sub, b, pf)
    -- The Bool literal clash is *always* armed: rules can merge `true ~ false` in-graph even
    -- when `false` never appears in the goal or hypotheses (`!true → false` mid-chain).
    do
      let bt := mkConst ``Bool.true
      let bf := mkConst ``Bool.false
      let pfTF? ← try
        let pf ← withLocalDeclD `h (← mkEq bt bf) fun h => do
          mkLambdaFVars #[h] (← mkNoConfusion (mkConst ``False) h)
        pure (some pf)
      catch _ => pure none
      if let some pf := pfTF? then notNeqs := notNeqs.push (bt, bf, pf)
    -- **Structure eta** (M9): assert `t = ⟨t.1, …, t.n⟩` for projected single-ctor all-data
    -- structure terms, so egg's congruence concludes `f a = f b` from `(f a).i = (f b).i`
    -- (`grind_etaStruct`'s `Prod` case). Seeded as ordinary ground equality facts (`facts.eqs`)
    -- so both sides reify through the shared atom table exactly like any equality hypothesis.
    let etaFacts ← structEtaFacts space
    pure { facts with eqs := facts.eqs ++ etaFacts, neqs := facts.neqs ++ extra ++ notNeqs }
  let eg ← EGraph.new
  -- Reify the goal, hypotheses, and disequalities on one shared atom table. A non-equational
  -- goal is also reified as a bare proposition, for forward-to-`True` closure.
  let ((goalEq?, goalProp?, sTrue, sFalse, hypInfos, neqs), rstate) ← ReifyM.run do
    let sTrue ← Egrind.reify (mkConst ``True)
    let sFalse ← Egrind.reify (mkConst ``False)
    let goalEq? ← match target.eq? with
      | some (_, l, r) => do pure (some (l, r, ← Egrind.reify l, ← Egrind.reify r))
      | none => pure none
    let goalProp? ← if goalEq?.isSome then pure none else pure (some (target, ← Egrind.reify target))
    let hypInfos ← facts.eqs.mapM fun (nm, a, b, pf) => do
      pure (nm, a, b, pf, ← Egrind.reify a, ← Egrind.reify b)
    let neqs ← facts.neqs.mapM fun (a, b, pf) => do
      pure (a, b, pf, ← Egrind.reify a, ← Egrind.reify b)
    pure (goalEq?, goalProp?, sTrue, sFalse, hypInfos, neqs)
  -- Local **∀-equation hypotheses** (`h : ∀ xs, l = r`, no `Prop` binders) become egg pattern
  -- rules, exactly like DB lemmas — reified over the *shared* atom table (their bodies mention
  -- goal fvars), named per-hypothesis, and resolved back to the hypothesis's own proof during
  -- reconstruction (`ruleProof?` checks the `hyps` map first; `applyStep` specializes the
  -- ∀-proof at the rewrite site like any theorem).
  let mut rstate := rstate
  let mut hypRules : Array (String × String × String) := #[]
  let mut hypRuleProofs : Array (String × Expr) := #[]
  let mut hri := 0
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isForall then
      let nm := s!"hyprule{hri}"
      let (rule?, rstate') ← try reifyEqType nm ty rstate catch _ => pure (none, rstate)
      rstate := rstate'
      if let some r := rule? then
        hypRules := hypRules.push r
        hypRuleProofs := hypRuleProofs.push (nm, ldecl.toExpr)
        hri := hri + 1
  -- M8 truth propagation: seed every propositional fact as `P = True` (`hn : ¬P` as
  -- `P = False`). Together with the `True`/`False` connective rules (`builtinLemmas`) and
  -- egg's congruence, this is grind's upward/downward propagation (`Propagate.lean`) done
  -- in-graph: `(a ∨ b) = True` and `a = False` collapse to `b = True` via `false_or`, etc.
  let mut propFacts : Array (String × Sexp × Bool × Expr) := #[]  -- (name, sP, isNeg, eqProof)
  let mut pi := 0
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    unless ← isProp ty do continue
    -- Equality hypotheses are *also* seeded as props: their sides are already ground rewrites,
    -- but rules like `Bool.and_eq_true` fire on the equality **term** `(a && b) = true`, which
    -- must therefore exist as a node in the `True` class.
    if ty.isForall then continue   -- ∀s are rules / E-match sources
    let (isNeg, p) :=
      if ty.isAppOfArity ``Not 1 then (true, ty.appArg!) else (false, ty)
    let pfEq ← if isNeg then mkAppM ``eq_false #[ldecl.toExpr]
               else mkAppM ``eq_true #[ldecl.toExpr]
    let (sp, rstate') ← ReifyM.run (Egrind.reify p) rstate
    rstate := rstate'
    propFacts := propFacts.push (s!"prop{pi}", sp, isNeg, pfEq)
    pi := pi + 1
  -- Seed the e-graph and assemble the loop's provenance.
  let mut hypProofs : Std.HashMap String Expr := {}
  for (nm, pf) in hypRuleProofs do
    hypProofs := hypProofs.insert nm pf
  for (nm, sp, isNeg, pfEq) in propFacts do
    eg.add sp
    eg.assert nm sp (if isNeg then sFalse else sTrue)
    hypProofs := hypProofs.insert nm pfEq
  -- Initial E-match search space and candidate theorems. Propositional hypotheses are part of
  -- it (grind internalizes every fact): stored-pattern matching (M7b) finds its triggers among
  -- them — `Rel b c` in the context must be matchable, not just the goal's own subterms.
  let mut searchSpace : Array Expr := #[target]
  for (_, a, b, _, _, _) in hypInfos do searchSpace := (searchSpace.push a).push b
  for (a, b, _, _, _) in neqs do searchSpace := (searchSpace.push a).push b
  for (ty, _) in ← propHyps do searchSpace := searchSpace.push ty
  let known := collectSubterms searchSpace
  -- M10: **instance-projection unfolding** — a term headed by a *class* projection
  -- (`NatCast.natCast (instNatCast …) n`) is definitionally its whnf; when that whnf is
  -- constructor-headed (an instance literal reduced away, `⟨n, 0⟩`), assert the rfl-backed
  -- equality so egg sees through the instance (grind's canonicalizer equivalence). Operator
  -- applications (`HAdd.hAdd …`) whnf to non-constructor heads and stay untouched — the rule
  -- set speaks their surface symbols.
  let mut unfoldFacts : Array (Expr × Expr) := #[]
  do
    let env ← getEnv
    for sub in known do
      if let .const h _ := sub.getAppFn then
        if let some pinfo := env.getProjectionFnInfo? h then
          if pinfo.fromClass then
            let w ← try whnf sub catch _ => pure sub
            if w != sub then
              -- A free-variable result is final too (`sizeOf (a : Nat)` whnfs to `a` —
              -- the exact fact the egg↔cutsat exchange needs).
              let ctorHeaded := match w.getAppFn with
                | .const n _ => match env.find? n with
                  | some (.ctorInfo _) => true
                  | _ => false
                | .fvar _ => !w.isApp
                | _ => w.isRawNatLit
              if ctorHeaded then
                unfoldFacts := unfoldFacts.push (sub, w)
  let mut ufi := 0
  let mut extraKnown : Array Expr := #[]
  for (sub, w) in unfoldFacts do
    let nm := s!"unfold{ufi}"
    ufi := ufi + 1
    let (ssub, rstate') ← ReifyM.run (Egrind.reify sub) rstate
    let (sw, rstate'') ← ReifyM.run (Egrind.reify w) rstate'
    rstate := rstate''
    eg.add ssub; eg.add sw; eg.assert nm ssub sw
    hypProofs := hypProofs.insert nm
      (← mkExpectedTypeHint (← mkEqRefl sub) (← mkEq sub w))
    extraKnown := extraKnown.push w
  if let some (_, _, sl, sr) := goalEq? then eg.add sl; eg.add sr
  if let some (_, sprop) := goalProp? then eg.add sprop
  for (nm, _, _, pf, sa, sb) in hypInfos do
    eg.add sa; eg.add sb; eg.assert nm sa sb
    hypProofs := hypProofs.insert nm pf
  for (_, _, _, sa, sb) in neqs do eg.add sa; eg.add sb
  -- `match` applications contribute their congruence equations (grind's `addMatchEqns`):
  -- conditional lemmas whose `discr = pattern` premises a split branch's equalities discharge,
  -- reducing the `match` to the selected alternative (M5).
  -- The relevance horizon is the whole search space's application heads — a refutation goal is
  -- often just `False`, so the useful symbols live in the *hypotheses*, not the target.
  let knownHeads := searchSpace.foldl (fun s e => s.union (appHeads e)) ({} : NameSet)
  -- The named (conclusion/premise-driven) path *and* the stored-pattern path both run: stored
  -- patterns are grind-faithful but goal-directed (a bare `@[grind]` implication's pattern set
  -- includes its conclusion), while the premise-enumerating `ematchForward` saturates pure
  -- forward chains the stored trigger would miss. `seen` dedups shared instances.
  -- One DB scan yields all three relevance sets (M15).
  let (dbEqs, dbConds, dbStored) ← gatherAllRelevant knownHeads
  -- M14: `@[grind funCC]`-tagged functions applied in the goal/context contribute their
  -- equation lemmas (function congruence up to unfolding).
  let funCCSet := (Lean.Meta.Grind.grindExt.getState (← getEnv)).funCC
  let mut funCCEqns : List Name := []
  for h in knownHeads.toList do
    if funCCSet.contains h then
      if let some eqns ← getEqnsFor? h then
        for e in eqns do funCCEqns := e :: funCCEqns
  -- M16: `sizeOf` reasoning — constructor `sizeOf_spec` equations join the rules whenever
  -- `sizeOf` and a constructor both appear among the known heads.
  let mut sizeofEqns : List Name := []
  if knownHeads.contains ``SizeOf.sizeOf then
    let env ← getEnv
    for h in knownHeads.toList do
      if let some (.ctorInfo _) := env.find? h then   -- constructor heads only
        let specName := h ++ `sizeOf_spec
        if env.contains specName then sizeofEqns := specName :: sizeofEqns
  let lemmas := (conditionalLemmas ++ extras ++ dbConds ++ funCCEqns
      ++ (← gatherMatchEqns known))
    |>.filter (fun n => !erased.contains n)
  -- M9: **projection-of-constructor** rules for the structures the goal/hypotheses use, at
  -- their *observed* universe instantiations — `S.f (S.mk …) ⇝ …`, proved by a closed `rfl`
  -- term carried on the hypRules/hypProofs path. (No new declarations: the async elaborator
  -- seals the environment against `addDecl` from inside a tactic, so the naive
  -- synthesize-a-theorem route works interpreted but silently fails under `lake build`.)
  -- These reduce a constructor produced by an *in-graph* rewrite under its projections —
  -- simp can reduce a visible `(⟨a,b⟩).1`, but not one that exists only inside an e-class.
  let mut seenStructs : Std.HashSet Expr := {}
  let mut pri := 0
  let env ← getEnv
  for sub in known do
    let .const n lvls := sub.getAppFn | continue
    let sInfo? : Option Name :=
      if let some pinfo := env.getProjectionFnInfo? n then
        match env.find? pinfo.ctorName with
        | some (.ctorInfo ci) => some ci.induct
        | _ => none
      else match env.find? n with
        | some (.ctorInfo ci) => if isStructure env ci.induct then some ci.induct else none
        | _ => none
    let some sName := sInfo? | continue
    let key := mkConst sName lvls
    if seenStructs.contains key then continue
    seenStructs := seenStructs.insert key
    let some (.inductInfo info) := env.find? sName | continue
    if info.isRec then continue
    let ctor := getStructureCtor env sName
    let ctorInfo ← getConstInfo ctor.name
    unless ctorInfo.levelParams.length == lvls.length do continue
    let ctorType := ctorInfo.type.instantiateLevelParams ctorInfo.levelParams lvls
    let fields := getStructureFields env sName
    let pairs ← try
      forallTelescope ctorType fun xs _ => do
        let inst := mkAppN (mkConst ctor.name lvls) xs
        let params := xs[0:info.numParams].toArray
        let mut pairs : Array (Expr × Expr) := #[]
        for i in [0:fields.size] do
          let some projFn := getProjFnForField? env sName fields[i]! | continue
          if info.numParams + i < xs.size then
            let lhs := mkAppN (mkConst projFn lvls) (params.push inst)
            let rhs := xs[info.numParams + i]!
            let eqTy ← mkEq lhs rhs
            let ty ← mkForallFVars xs eqTy
            -- Ascribe `lhs = rhs`: a bare `Eq.refl lhs` *infers* as `lhs = lhs`, and replay
            -- (`applyStep`) reads the equation off the proof's type — the un-reduced RHS would
            -- desynchronize the replayed term from egg's expected next term.
            let pf ← mkLambdaFVars xs (← mkExpectedTypeHint (← mkEqRefl lhs) eqTy)
            pairs := pairs.push (ty, pf)
        pure pairs
    catch _ => pure #[]
    for (ty, pf) in pairs do
      let nm := s!"projrule{pri}"
      let (rule?, rstate') ← try reifyEqType nm ty rstate catch _ => pure (none, rstate)
      rstate := rstate'
      if let some r := rule? then
        hypRules := hypRules.push r
        hypProofs := hypProofs.insert nm pf
        pri := pri + 1
  -- DB theorems for **stored-pattern** matching (M7b), activated grind-style: every pattern
  -- symbol occurs among the goal/hypothesis application heads. Suppressed under `only`.
  -- M14: the stored patterns *are* grind's `symbol prio`/`!`-selected ones (computed at
  -- attribute registration); egrind additionally orders `minIndexable`-flagged theorems first
  -- (grind's index-preference) so their instances land before broader patterns'.
  let stored := if onlyLocal then #[] else
    let kept := dbStored.filter fun t => match t.origin with
      | .decl d => !erased.contains d
      | _ => true
    (kept.filter (·.minIndexable)) ++ (kept.filter (!·.minIndexable))
  let known := known ++ collectSubterms extraKnown
  let _ := dbEqs   -- the eq set installs through `refreshRules`' own gather (heads may grow)
  let st : Loop := {
    eg, rstate, hypProofs, known, stored, maxInstances,
    derived := #[], seen := {}, lemmas, ruleNames := {}, count := 0, onlyLocal, extras, erased,
    hypRules, decideCache }
  let st ← st.refreshRules
  satLoop goal target goalEq? goalProp? sTrue sFalse neqs maxRounds caps st 0 graphConds?
    derivedEqs? derivedFacts? goalAliases? acProver?

end Egrind
