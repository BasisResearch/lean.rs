import Lean
import Egrind.Reify
import EggExpl

/-!
# M1: reconstructing a kernel-checked proof from egg's explanation

egg proves `lhs = rhs` and hands back a **structured explanation** (`EggExpl`): an ordered
chain of single-rule rewrites, each carrying its rule name, direction, and the *path* to the
rewrite site (see `rust/src/egrind.rs`). This module turns that chain into a real Lean proof
term the kernel checks — the soundness path FINDINGS/E3 anticipated.

The key move avoids inverting egg terms back into Lean `Expr`s: we start from the *real* goal
`lhs : Expr` and **replay** egg's steps on it. For each step we navigate `lhs` to the rewrite
site, apply the step's Lean lemma there (unifying to recover the instance), and lift the site
equality to the whole term by positional congruence (`congrArg` through an abstracted motive).
Composing the steps with `Eq.trans` yields `lhs = rhs`, checked by the kernel — no oracle.

M1 covers the rules backed by *unconditional* Lean equations; conditional rules (e.g. `mul-div`,
which needs `b ≠ 0`) and DB-sourced rules come in M1.C.
-/

open Lean Meta

namespace Egrind

/-- Provenance for reconstruction: how each egg rule name maps back to a Lean **proof term** of
its equation. `hyps` covers local hypotheses asserted into egg (rule name → the hypothesis's
`fvar`); any other name is a global theorem (rule name = its declaration), resolved to a constant
with fresh universe metavariables. The proof term is then specialized to the rewrite site. -/
def ruleProof? (rule : String) (hyps : Std.HashMap String Expr) : MetaM (Option Expr) := do
  if let some h := hyps[rule]? then
    return some h
  let n := rule.toName
  if n.isAnonymous then return none
  if (← getEnv).contains n then
    return some (← mkConstWithFreshMVarLevels n)
  else
    return none

/-- egg-child `i` is Lean app-arg `i` (the reifier maps `f a₀ … aₙ` → `(f a₀' … aₙ')` over
*every* argument), so navigation and positional replacement are uniform over `getAppArgs` —
except `ite`/`dite`, reified without their type/`Decidable` children (`[cond, then, else]`). -/
def childAt? (e : Expr) (i : Nat) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
    match i with
    | 0 => e.getAppArgs[1]?
    | 1 => e.getAppArgs[3]?
    | 2 => e.getAppArgs[4]?
    | _ => none
  else e.getAppArgs[i]?

/-- Replace the `i`-th argument of an application (the `ite`/`dite` mapping as `childAt?`). -/
def setChild (e : Expr) (i : Nat) (c : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
    match i with
    | 0 => mkAppN e.getAppFn (e.getAppArgs.set! 1 c)
    | 1 => mkAppN e.getAppFn (e.getAppArgs.set! 3 c)
    | 2 => mkAppN e.getAppFn (e.getAppArgs.set! 4 c)
    | _ => e
  else mkAppN e.getAppFn (e.getAppArgs.set! i c)

/-- Navigate `e` down `path` (egg child indices) to the subterm at the rewrite site. -/
def navigate (e : Expr) : List Nat → MetaM Expr
  | [] => return e
  | i :: rest => do
    let some c := childAt? e i
      | throwError "egrind reconstruct: path index {i} out of range at{indentExpr e}"
    navigate c rest

/-- Rebuild `e` with the subterm at `path` replaced by `repl` (positional — exactly the one
occurrence egg rewrote, never all occurrences). -/
partial def replaceAtPath (e : Expr) (path : List Nat) (repl : Expr) : MetaM Expr := do
  match path with
  | [] => return repl
  | i :: rest => do
    let some c := childAt? e i
      | throwError "egrind reconstruct: bad path at{indentExpr e}"
    return setChild e i (← replaceAtPath c rest repl)

/-- Parse `"0/1/2"` (egg's `/`-joined child path) into `[0,1,2]`; `""` → `[]` (the root). -/
def parsePath (s : String) : List Nat :=
  if s.isEmpty then [] else (s.splitOn "/").filterMap (·.toNat?)

/-- The canonical `Nat` numeral `@OfNat.ofNat Nat n (instOfNatNat n)` (how goal/pattern terms
spell a literal), so a reduced index re-spells to match the goal's form. -/
private def mkNatNumeral (n : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkNatLit n)
    (mkApp (mkConst ``instOfNatNat) (mkNatLit n))

/-- Reduce closed `Nat`-literal arithmetic (`2 + 1 → 3`, and `*`/`-`) to a numeral, recursively,
**without** unfolding WF recursors / structure-wrapped arithmetic. This lets a dependent type index
`Fin (2 + 1)` (a stored pattern's `Fin (?n+1)` after `?n := 2`) match the goal's `Fin 3` via a cheap
`reducible` `isDefEq`, instead of a full-transparency one — the latter is a measured mathlib whnf
bomb (5–10× whole-file slowdown, `Nat.modCore` WF unfolding). -/
partial def reduceGroundNatArith (e : Expr) : Expr :=
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs.map reduceGroundNatArith
    let e' := mkAppN f args
    let lit? : Option Nat :=
      if let some n := e'.rawNatLit? then some n
      else if e'.isAppOfArity ``OfNat.ofNat 3 then e'.getAppArgs[1]!.rawNatLit?
      else none
    match lit? with
    | some _ => e'   -- already a literal; leave as-is
    | none =>
      let binOp? (nm : Name) : Option (Nat × Nat) :=
        if e'.isAppOfArity nm 6 then
          let a := e'.getAppArgs[4]!; let b := e'.getAppArgs[5]!
          let val (x : Expr) : Option Nat :=
            if let some n := x.rawNatLit? then some n
            else if x.isAppOfArity ``OfNat.ofNat 3 then x.getAppArgs[1]!.rawNatLit? else none
          match val a, val b with | some m, some n => some (m, n) | _, _ => none
        else none
      if let some (m, n) := binOp? ``HAdd.hAdd then mkNatNumeral (m + n)
      else if let some (m, n) := binOp? ``HMul.hMul then mkNatNumeral (m * n)
      else if let some (m, n) := binOp? ``HSub.hSub then mkNatNumeral (m - n)
      else e'
  | _ => e

/-- Unify a theorem's LHS pattern with a goal subterm. When both sides are applications of the
same constant, unify **argument-wise first**: plain `isDefEq` eagerly *reduces* a ground redex
(e.g. a `match` application whose discriminant is a constructor collapses by iota) instead of
assigning the pattern's metavariables, so a matcher-headed pattern would never match its own
redex. Falls back to reducible+instances `isDefEq` (with a targeted ground-`Nat` reduction). Both
attempts are checkpointed (no partial assignments leak on failure). -/
partial def unifyPattern (pat sub : Expr) : MetaM Bool := do
  -- **Nat-offset patterns** (grind's offset E-matching): `?n + k` with `k` a literal matches
  -- a literal `m ≥ k` by assigning `?n := m - k` — plain unification cannot see `2` as
  -- `0 + 2`, so `Even (?n + 2)` would never match the goal `Even 2`.
  let getNatLit? (e : Expr) : Option Nat :=
    if let some n := e.rawNatLit? then some n
    else if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]!.rawNatLit?
    else none
  let tryOffset : MetaM Bool := do
    unless pat.isAppOfArity ``HAdd.hAdd 6 do return false
    let base := (← instantiateMVars pat.getAppArgs[4]!)
    unless base.isMVar do return false
    let some k := getNatLit? pat.getAppArgs[5]! | return false
    let some m := getNatLit? (← instantiateMVars sub) | return false
    unless (← inferType sub).isConstOf ``Nat && m ≥ k do return false
    isDefEq base (mkNatLit (m - k))
  let tryFO : MetaM Bool := do
    let .const pn plvls := pat.getAppFn | return false
    let .const sn slvls := sub.getAppFn | return false
    unless pn == sn && pat.getAppNumArgs == sub.getAppNumArgs do return false
    for pl in plvls, sl in slvls do
      unless ← isLevelDefEq pl sl do return false
    for pa in pat.getAppArgs, sa in sub.getAppArgs do
      unless ← unifyPattern pa sa do return false
    return true
  if ← checkpointDefEq tryFO then return true
  if ← (try checkpointDefEq tryOffset catch _ => pure false) then return true
  -- Fallback unification at reducible+instances transparency (grind's E-match posture):
  -- full-transparency defeq here unfolds structure-wrapped arithmetic (`UInt8.sub` →
  -- symbolic `Nat.modCore` WF recursion) past `maxRecDepth` — the mathlib-scale whnf bomb.
  -- Per-pair budget (M15): matching runs over sources × candidates; one pathological pair
  -- (set-membership unfolding, `Ico`/`setOf` chains) must cost its own small budget, not
  -- the command's — the 260-file mathlib heartbeat class is this product left unbounded.
  let hb ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun ctx => {
        ctx with maxHeartbeats := 2000 * 1000, initHeartbeats := hb }) do
      if ← checkpointDefEq <| withReducibleAndInstances <| isDefEq pat sub then return true
      -- Reducible+instances unfolds instances but **not** `Nat.add`, so a dependent type index
      -- `Fin (?n + 1)` that became `Fin (2 + 1)` after `?n := 2` fails to match the goal's `Fin 3`.
      -- A *targeted* fix: reduce only closed `Nat`-literal arithmetic to numerals (no WF/structure
      -- unfolding), then retry at reducible+instances. A prior full-transparency `isDefEq` here was
      -- a measured mathlib whnf bomb (11/121 prior-PASS files regressed, 5–10× slower); this keeps
      -- the dependent-index/numeral matches without that cost.
      let pat' := reduceGroundNatArith (← instantiateMVars pat)
      let sub' := reduceGroundNatArith (← instantiateMVars sub)
      if !(pat' == pat && sub' == sub) then
        if ← checkpointDefEq <| withReducibleAndInstances <| isDefEq pat' sub' then return true
      -- Last resort: full-transparency `isDefEq`, but under a **tight** heartbeat cap so a genuine
      -- whnf bomb (structure-wrapped `Nat.modCore` WF unfolding) dies in ~ms and degrades to "no
      -- match", while a *cheap* full-defeq match (e.g. `ToInt`/`BitVec` bridges, `Vector` `==`) still
      -- lands. The un-capped version regressed 11/121 mathlib files 5–10×; this bounds that.
      let hb2 ← IO.getNumHeartbeats
      tryCatchRuntimeEx
        (withTheReader Core.Context (fun ctx => {
            ctx with maxHeartbeats := 30 * 1000, initHeartbeats := hb2 }) do
          checkpointDefEq <| isDefEq pat sub)
        (fun _ => pure false))
    (fun _ => pure false)

/-! ### M7c — e-class E-matching: parse egg-derived terms back into `Expr`s

`EGraph.class_reprs` extracts every e-class's best representative as an s-expression string;
parsing it through the reify state's inverse map (`symToExpr` + literals) yields an `Expr` that
exists only *inside* the e-graph — a term egg derived (e.g. by congruence or rewriting) that is
not a subterm of the goal or any hypothesis. Adding those to the E-match search space lets
instantiation chains trigger on them, grind's e-graph-matching behavior. Imprecision is sound:
a parsed term is only a *candidate* — every emitted instance still carries a closed proof, and
an ill-typed candidate just fails unification. -/

private inductive PTree where
  | atom (s : String)
  | node (head : String) (args : List PTree)

private partial def parseSTree : List String → Option (PTree × List String)
  | [] => none
  | "(" :: h :: rest => go h [] rest
  | ")" :: _ => none
  | a :: rest => some (.atom a, rest)
where
  go (h : String) (args : List PTree) (cur : List String) : Option (PTree × List String) :=
    match cur with
    | ")" :: rest' => some (.node h args.reverse, rest')
    | [] => none
    | cur => do
      let (t, rest') ← parseSTree cur
      go h (t :: args) rest'

private def tokenizeSexp (s : String) : List String :=
  let s := s.replace "(" " ( " |>.replace ")" " ) "
  (s.splitOn " ").filter (· ≠ "")

private def symExpr? (st : ReifyState) (s : String) : Option Expr :=
  if s.startsWith "#str:" then some (mkStrLit ((s.drop 5).toString))
  else if s.startsWith "#" then ((s.drop 1).toString.toNat?).map fun n => .lit (.natVal n)
  else st.symToExpr[s]?

private partial def ptreeExpr? (st : ReifyState) : PTree → Option Expr
  | .atom s => symExpr? st s
  | .node h args => do
    let f ← symExpr? st h
    let as ← args.mapM (ptreeExpr? st)
    return mkAppN f as.toArray

/-- Parse one e-class representative line into an `Expr`, `none` on any unknown symbol. -/
def parseClassRepr? (st : ReifyState) (line : String) : Option Expr := do
  let (t, rest) ← parseSTree (tokenizeSexp line)
  guard rest.isEmpty
  ptreeExpr? st t

/-- Does `e` mention the proof-irrelevance *marker* (`«egrind.proof»`, not a real constant)?
Marker-containing exprs may be *matched against* (proof atoms), but must never be used to
**build** terms or proofs — an emitted term mentioning the marker fails elaboration with
"unknown constant" (the mathlib v8 regression). -/
def hasProofMarker (e : Expr) : Bool :=
  (e.find? fun s => s.isConstOf `«egrind.proof»).isSome

/-- Make an inverse-parsed term well-typed: the inverse map keeps *one* universe instantiation
per constant symbol, so a parsed term can pair, say, `List.nil.{u}` with `Nat` — ill-typed.
Replace every constant's levels with fresh metavariables and let `Meta.check` solve them from
the actual argument types; `none` if the term doesn't check even then. -/
def relevelChecked (e : Expr) : MetaM (Option Expr) := do
  -- Proof-irrelevant atoms parse back as applications of the `«egrind.proof»` *marker* — not a
  -- real constant, so `check` can never succeed on a term containing one. Those pass through
  -- unchecked (the pre-relevel behavior); rejecting them wholesale regressed every
  -- proof-carrying theory (`Fin.mk` literals, cutsat certificates).
  if (e.find? fun s => s.isConstOf `«egrind.proof»).isSome then
    return some e
  -- `check` can `whnf` its way into a heartbeat blowup — a *runtime* exception plain `catch`
  -- skips, killing the whole goal. Give it its own small budget and swallow the timeout.
  let hb ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun ctx => {
        ctx with
        maxHeartbeats := 20000 * 1000
        initHeartbeats := hb }) do
      -- Fast path: most candidates are already well-typed as stored.
      if ← (try Meta.check e; pure true catch _ => pure false) then
        return some e
      let e' ← Core.transform e (pre := fun s => do
        match s with
        | .const n ls => return .done (.const n (← ls.mapM fun _ => mkFreshLevelMVar))
        | _ => return .continue)
      try
        Meta.check e'
        return some (← instantiateMVars e')
      catch _ => return none)
    (fun _ => return none)

/-- Lift `eq : site = next` at `path` within `cur` to a whole-term equality, folding up the
path with positional congruence — except at an `ite` **condition** boundary, where the
`Decidable` instance argument depends on the condition: a positional motive is ill-typed
there (the instance still mentions the old condition), so the step is wrapped with
`ite_congr` and the instance re-synthesized for the new condition (M11). -/
partial def liftEq (cur : Expr) (path : List Nat) (next : Expr) (eq : Expr) :
    MetaM (Expr × Expr) := do
  match path with
  | [] => return (next, eq)
  | i :: rest => do
    let some c := childAt? cur i
      | throwError "egrind reconstruct: bad path at{indentExpr cur}"
    let (c', ceq) ← liftEq c rest next eq
    if cur.isAppOfArity ``ite 5 && i == 0 then
      let args := cur.getAppArgs
      let newInst ← synthInstance (mkApp (mkConst ``Decidable) c')
      let cur' := mkAppN cur.getAppFn ((args.set! 1 c').set! 2 newInst)
      let h2 ← withLocalDeclD `hc c' fun hc => do
        mkLambdaFVars #[hc] (← mkEqRefl args[3]!)
      let h3 ← withLocalDeclD `hnc (mkNot c') fun hnc => do
        mkLambdaFVars #[hnc] (← mkEqRefl args[4]!)
      -- `@ite_congr α b c x y u v s inst h₁ h₂ h₃` — the old-side instance `s` is a strict
      -- implicit nothing forces, so both instances are supplied explicitly.
      return (cur', ← mkAppOptM ``ite_congr
        #[none, none, none, none, none, none, none,
          some args[2]!, some newInst, some ceq, some h2, some h3])
    else
      let cur' := setChild cur i c'
      let ty ← inferType c
      let motive := mkLambda `x .default ty (setChild cur i (mkBVar 0))
      return (cur', ← mkCongrArg motive ceq)

/-- Apply one explanation step to `cur`: at `path`, use `rule` (forward/backward) to rewrite the
site, and lift the site equality to the whole term. Returns the rewritten term and a proof
`cur = next`. -/
def applyStep (cur : Expr) (rule : String) (fwd : Bool) (path : List Nat)
    (hyps : Std.HashMap String Expr) (expectedSite? : Option Expr := none) :
    MetaM (Expr × Expr) := do
  -- A `!rev`-suffixed rule is the bidirectional twin: same lemma, opposite direction.
  let (rule, fwd) :=
    if rule.endsWith "!rev" then (rule.dropEnd 4 |>.toString, !fwd) else (rule, fwd)
  let some lem ← ruleProof? rule hyps
    | throwError "egrind reconstruct: no Lean proof for egg rule `{rule}`"
  -- Synthesized projection rules are closed, universe-*parametric* lambdas, but egg patterns
  -- are level-erased — one pattern (and so one rule name) serves every instantiation the goal
  -- mentions (`Prod.{u,v}` and `Prod.{v,u}` both occur around `Prod.swap`). Generalize the
  -- stored proof's level params to fresh metavariables so the site match picks the right one.
  let lem ← if rule.startsWith "projrule" then do
      let lvlParams := (collectLevelParams {} lem).params
      if lvlParams.isEmpty then pure lem
      else do
        let fresh ← lvlParams.toList.mapM fun _ => mkFreshLevelMVar
        pure (lem.instantiateLevelParams lvlParams.toList fresh)
    else pure lem
  let site ← navigate cur path
  -- Instantiate the equation's binders with metavariables; `L = R` is its equation.
  -- `instantiateMVars` is load-bearing: an `induction`-created hypothesis's type can be a
  -- *delayed-assignment* metavariable application (`?m head tail`) that only instantiates to
  -- the equation — un-instantiated, `eq?` sees an mvar-headed app and the rule looks like
  -- "not an equation".
  let (mvars, _, body) ← forallMetaTelescope (← instantiateMVars (← inferType lem))
  -- `induction`-introduced hypotheses can carry `.mdata` wrappers that defeat `Expr.eq?`.
  let body := body.consumeMData
  -- An `↔`-stated rule converts to an equation via `propext` (matching `reifyEqType`).
  let (lhs, rhs, lemApp) ← match body.eq? with
    | some (_, l, r) => pure (l, r, mkAppN lem mvars)
    | none => match body.iff? with
      | some (l, r) => pure (l, r, mkApp3 (mkConst ``propext) l r (mkAppN lem mvars))
      | none => throwError "egrind reconstruct: rule `{rule}` is not an equation"
  let lemSymm ← mkEqSymm lemApp
  -- Forward: the site matches the lemma LHS and rewrites to the RHS; backward: the reverse.
  let (matchSide, otherSide, siteProof) :=
    if fwd then (lhs, rhs, lemApp) else (rhs, lhs, lemSymm)
  -- FO-first matching (`unifyPattern`): plain `isDefEq` eagerly iota-reduces a ground
  -- proj-of-ctor / match redex at the site instead of assigning the lemma's metavariables.
  unless (← unifyPattern matchSide site) do
    throwError "egrind reconstruct: rule `{rule}` {if fwd then "LHS" else "RHS"} \
      {indentExpr matchSide}\ndoes not match the site{indentExpr site}"
  -- Residual metavariables (a rule whose match side drops binders — `sum_nil` backward has RHS
  -- `0`, constraining *nothing*) bind against the **explanation's own step term** at the site
  -- (inverse-parsed, releveled to well-typedness), which records exactly the instantiation egg
  -- used. Unconstrained mvars left here are poison: later argwise unifications assign them
  -- piecemeal (`?α := Nat` from one step, its level `?u := u_1` from another) with nothing
  -- enforcing consistency, and replay dies steps later on the ill-typed subterm.
  do
    let os ← instantiateMVars otherSide
    if os.hasExprMVar then
      if let some expected := expectedSite? then
        discard <| try checkpointDefEq (isDefEq otherSide expected) catch _ => pure false
  -- Class binders still unassigned (`[LawfulBEq α]` never occurs in the equation's sides) are
  -- synthesized here.
  for mv in mvars do
    unless ← mv.mvarId!.isAssigned do
      let mty ← instantiateMVars (← inferType mv)
      if (← isClass? mty).isSome then
        if let .some inst ← trySynthInstance mty then
          mv.mvarId!.assign inst
  let nextSite ← instantiateMVars otherSide
  -- A marker-containing next term would poison the whole reconstructed proof with a
  -- nonexistent constant — fail this step loud instead (caught upstream as a failed
  -- instance/closure, never an ill-formed proof).
  if hasProofMarker nextSite then
    throwError "egrind reconstruct: step result mentions the proof marker"
  let siteEq ← instantiateMVars siteProof  -- : site = nextSite
  liftEq cur path nextSite siteEq

/-- Reconstruct a kernel-checked proof of `lhs = <egg's final term>` by replaying every step of
egg's explanation onto the real `lhs : Expr`. `hyps` gives the proof term for each rule that is
a local hypothesis. Returns `(finalExpr, proof : lhs = finalExpr)`. -/
def reconstruct (lhs : Expr) (expl : EggExpl) (hyps : Std.HashMap String Expr := {})
    (rstate? : Option ReifyState := none) : MetaM (Expr × Expr) := do
  let n := expl.num_steps.toNatClampNeg
  let mut cur := lhs
  let mut proof ← mkEqRefl lhs
  for i in [1:n] do
    let rule := expl.step_rule (Int64.ofNat i)
    let fwd  := expl.step_forward (Int64.ofNat i)
    let path := parsePath (expl.step_path (Int64.ofNat i))
    -- The step's own term (inverse-parsed at the rewrite site) pins instantiations the site
    -- match cannot (rule sides that drop binders).
    let expectedSite? ← do
      match rstate? with
      | none => pure none
      | some rstate =>
        try
          match parseClassRepr? rstate (expl.step_term (Int64.ofNat i)).render with
          | some whole => relevelChecked (← navigate whole path)
          | none => pure none
        catch _ => pure none
    let (next, stepProof) ← applyStep cur rule fwd path hyps expectedSite?
    proof ← mkEqTrans proof stepProof
    cur := next
  return (cur, proof)

end Egrind
