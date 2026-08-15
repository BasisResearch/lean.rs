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

/-- Reify an unconditional equational **type** `∀ xs, lhs = rhs` into an egg rewrite
`(ruleName, lhsPat, rhsPat)` over the given reify state (pass `{}` for a standalone table;
pass the loop's shared table when the type mentions goal-shared fvars — local `∀`-equation
hypotheses). Returns `none` (and the state unchanged) if the type is not an unconditional
equation or does not reify. -/
def reifyEqType (ruleName : String) (ty : Expr) (rstate : ReifyState) :
    MetaM (Option (String × String × String) × ReifyState) := do
  forallTelescope ty fun xs body => do
    -- Reject side conditions: any bound variable of `Prop` type is a hypothesis (M2
    -- territory) — *except* class binders (`[LawfulBEq α]`): they never occur in the
    -- equation's sides, and reconstruction synthesizes them (`applyStep`).
    for x in xs do
      let xty ← inferType x
      if (← Meta.isProp xty) && (← Meta.isClass? xty).isNone then return (none, rstate)
    -- `Iff` conclusions reify like equations (reconstruction converts via `propext`) — this
    -- opens the very large `↔`-stated simp/grind lemma space to the egg path (M9).
    let (lhs, rhs) ← match body.eq? with
      | some (_, l, r) => pure (l, r)
      | none => match body.iff? with
        | some (l, r) => pure (l, r)
        | none => return (none, rstate)
    -- Map each bound variable to a pattern variable `?vᵢ`.
    let idxOf : Std.HashMap FVarId Nat :=
      xs.zipIdx.foldl (fun m (x, i) => m.insert x.fvarId! i) {}
    -- **Growing recursive unfoldings are not egg rules** (M15): a rule whose RHS re-applies
    -- its own LHS head to a *composite* argument over pattern variables
    -- (`f.eq_def : f n m = if … f (n+1) m …`) makes egg unfold unboundedly until the node
    -- cap, and every Lean-side pass then scans a 10k-node graph. grind treats these as
    -- E-match theorems firing once per call site — routing to the stored/conditional
    -- matchers reproduces that. Pure reshuffles (`add_assoc`: lh-headed or bare-variable
    -- arguments only) stay egg rules.
    if let .const lh _ := lhs.getAppFn then
      if lhs.isApp then
        let lhsArgs := lhs.getAppArgs
        let hasPatVar (e : Expr) : Bool :=
          Option.isSome <| e.find? fun v =>
            match v with
            | .fvar fid => idxOf.contains fid
            | _ => false
        -- Positional growth analysis against the LHS arguments: an index *grows* when a bare
        -- LHS variable maps to a composite (non-lh-headed) term over pattern variables
        -- (`f ?n ↦ f (?n+1)`); it *shrinks* when an LHS composite maps to a bare variable it
        -- contains (`foldl op init (?x :: ?xs) ↦ foldl op (op init ?x) ?xs` — the list
        -- argument shrinks, so egg's unfolding is structurally bounded and stays a rule).
        let growing := Option.isSome <| rhs.find? fun sub =>
          match sub.getAppFn with
          | .const n _ =>
            if n != lh || sub.getAppNumArgs != lhsArgs.size then false
            else Id.run do
              let rargs := sub.getAppArgs
              let mut grows := false
              let mut shrinks := false
              for la in lhsArgs, ra in rargs do
                if la.isFVar && ra.isApp then
                  let raOther := match ra.getAppFn with
                    | .const m _ => m != lh
                    | _ => true
                  if raOther && hasPatVar ra then grows := true
                if la.isApp && ra.isFVar && hasPatVar la then
                  if (la.find? (· == ra)).isSome then shrinks := true
              return grows && !shrinks
          | _ => false
        if growing then return (none, rstate)
    let patVar? := fun fid => idxOf[fid]?
    -- Instance wildcards: canonical per-lemma variables (same instance expr → same var, so
    -- both sides stay linked), numbered after the binder variables.
    let instMap ← IO.mkRef ({} : Std.HashMap Expr Nat)
    let nextIdx ← IO.mkRef xs.size
    let instVar? : Expr → ReifyM (Option Nat) := fun inst => do
      if let some i := (← instMap.get)[inst]? then return some i
      let i ← nextIdx.get
      nextIdx.set (i + 1)
      instMap.modify (·.insert inst i)
      return some i
    -- RHS instances wildcard ONLY when the LHS bound the same instance — an RHS-only
    -- wildcard is an unbound egg variable and the whole rule is rejected (the rewrite
    -- *creates* the RHS node, so a concrete spelling there is ours to choose).
    let instVarRhs? : Expr → ReifyM (Option Nat) := fun inst => do
      pure (← instMap.get)[inst]?
    let (lpat, rstate) ← ReifyM.run (reifyWith patVar? (some instVar?) lhs) rstate
    let (rpat, rstate) ← ReifyM.run (reifyWith patVar? (some instVarRhs?) rhs) rstate
    return (some (ruleName, lpat.render, rpat.render), rstate)

/-- Global `reifyLemma` memo (M15): whether (and how) a declaration reifies to an egg rule
depends only on its immutable statement, and the rendering is content-derived — but the DB
gathers re-reified every relevant theorem per goal per round, the dominant mathlib-scale
whnf cost (arbitrary env statements get telescoped/`isProp`d). One entry per declaration,
process-lifetime. -/
initialize reifyLemmaCache : IO.Ref (Std.HashMap Name (Option (String × String × String))) ←
  IO.mkRef {}

/-- Reify an equational theorem `name : ∀ xs, lhs = rhs` into an egg rewrite `(ruleName, lhsPat,
rhsPat)`. Returns `none` if the theorem is not an unconditional equation or does not reify. -/
def reifyLemma (name : Name) : MetaM (Option (String × String × String)) := do
  if let some r := (← reifyLemmaCache.get)[name]? then return r
  let info ← getConstInfo name
  let r ← try
    pure (← reifyEqType name.toString info.type {}).1
  catch _ => pure none   -- e.g. a variable-headed application: not egg-expressible
  reifyLemmaCache.modify (·.insert name r)
  return r

/-- Pattern-head memo (M15), keyed by the patterns' expression hashes: the head-symbol sets
drive DB activation and were recomputed per theorem per gather call. A hash collision only
mis-activates a rule (soundness untouched — instances still carry closed proofs). -/
initialize patSymsCache : IO.Ref (Std.HashMap UInt64 NameSet) ← IO.mkRef {}

/-- The union of application-head constants across an E-match theorem's stored patterns. -/
def patSymsOf (thm : Lean.Meta.Grind.EMatchTheorem) : BaseIO NameSet := do
  let key := thm.patterns.foldl (fun h p => mixHash h p.hash) 7
  if let some s := (← patSymsCache.get)[key]? then return s
  let s := thm.patterns.foldl (init := ({} : NameSet)) fun s p => s.union (appHeads p)
  patSymsCache.modify (·.insert key s)
  return s

/-- `!=` unfolds to `!(a == b)` definitionally; no core lemma states it, so egrind carries
its own (an egg rule that lets `bne` collapse through the `==`/`not` machinery). -/
theorem bne_unfold {α : Type u} [BEq α] (a b : α) : (a != b) = !(a == b) := rfl

/-- Truncated-subtraction totality: one of the two differences is zero. Seeded per `Nat`-sub
site (with `sub_ident`) so cutsat + the splitter decide truncated subtraction, omega's
encoding. -/
theorem sub_total (a b : Nat) : a - b = 0 ∨ b - a = 0 :=
  (Nat.le_total a b).imp Nat.sub_eq_zero_of_le Nat.sub_eq_zero_of_le

/-- The linear identity coupling the two truncated differences. -/
theorem sub_ident (a b : Nat) : (a - b) + b = (b - a) + a := by omega

/-- `Int.toNat` case split, seeded per `toNat` site. -/
theorem toNat_cases (a : Int) : ((a.toNat : Int) = a) ∨ a.toNat = 0 := by
  rcases Int.le_total 0 a with h | h
  · exact .inl (Int.toNat_of_nonneg h)
  · exact .inr (Int.toNat_eq_zero.mpr h)

/-- Materialized recurrence for sums of ranges. The list equations otherwise create the useful
arithmetic RHS only inside egg, where cutsat cannot consume it. -/
theorem sum_range_succ (n : Nat) :
    (List.range (n + 1)).sum = (List.range n).sum + n := by
  simp [List.range_succ]

/-- A singleton append adds exactly one valid index, so dropping at any valid index preserves
the singleton tail. This packages the arithmetic side condition for Lean E-matching. -/
theorem drop_append_singleton_of_lt_length {xs : List α} {x : α} {i : Nat}
    (h : i < (xs ++ [x]).length) : (xs ++ [x]).drop i = xs.drop i ++ [x] := by
  apply List.drop_append_of_le_length
  exact Nat.le_of_lt_succ (by simpa using h)

/-- A small built-in set of unconditional `Nat` identities, so the common arithmetic goals close
even before any `@[grind]` lemma is consulted. These are ordinary theorems, reified exactly like
any DB-sourced one — no hardcoded egg rules. -/
def builtinLemmas : List Name :=
  [``Nat.mul_comm, ``Nat.add_comm, ``Nat.add_one, ``Nat.mul_one, ``Nat.one_mul,
   ``Nat.add_zero, ``Nat.zero_add, ``Nat.mul_zero, ``Nat.zero_mul,
   ``Nat.add_assoc, ``Nat.mul_assoc, ``Nat.pow_add,
   -- M8 truth propagation: `True`/`False` collapse through the propositional connectives.
   -- With every propositional fact seeded as `P = True` (`¬P` as `P = False`), these rules +
   -- egg's congruence do grind's upward/downward propagation (`Propagate.lean`) in-graph.
   ``true_and, ``and_true, ``false_and, ``and_false,
   ``true_or, ``or_true, ``false_or, ``or_false,
   ``not_true_eq_false, ``not_false_eq_true,
   -- Integer division identities (M16): division by the unit constants is unconditional —
   -- these let dependent-type goals over `a / 0`, `a / 1`, `a / -1` merge with their reduced
   -- forms (grind normalizes these away; our keepShape exemption can preserve them).
   ``Int.ediv_zero, ``Int.ediv_one, ``Int.ediv_neg, ``Int.zero_ediv, ``Int.neg_neg,
   -- Unconditional truncated-`Nat`-subtraction identities (M9).
   ``Nat.add_sub_cancel, ``Nat.add_sub_cancel_left,
   -- `Bool` connective collapse (M9) — the `Bool`-valued mirror of the M8 truth propagation:
   -- a `b = true/false` hypothesis is a ground rewrite, and these rules collapse `&&`/`||`/`!`
   -- around the known value.
   ``Bool.false_and, ``Bool.true_and, ``Bool.and_false, ``Bool.and_true,
   ``Bool.false_or, ``Bool.true_or, ``Bool.or_false, ``Bool.or_true,
   ``Bool.not_true, ``Bool.not_false,
   -- `Bool`→`Prop` decomposition equations: `(a && b) = true` collapses to a conjunction the
   -- downward `∧`-propagation then takes apart; `(!b) = true/false` flips the literal.
   ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true', ``Bool.not_eq_false',
   ``Bool.not_eq_true, ``Bool.not_eq_false, ``Bool.or_eq_false_iff,
   ``Egrind.bne_unfold, ``beq_self_eq_true,
   -- Bool + Prop idempotence (nonlinear egg patterns — egg supports repeated vars).
   ``Bool.and_self, ``Bool.or_self, ``Bool.not_not, ``BEq.comm,
   ``and_self, ``or_self, ``Classical.not_not,
   -- List append units — `only` mode suppresses the DB, but grind's AC handles identity
   -- elements instance-wise, so the units must hold as builtins.
   ``List.append_nil, ``List.nil_append, ``List.append_assoc,
   ``List.sum_append, ``List.sum_cons, ``List.sum_nil, ``List.take_length,
   ``Egrind.sum_range_succ,
   -- Grind algebra-class axioms as egg rules — instance wildcards make the patterns
   -- spelling-blind, so the class-generic `0`/`1` literals match any defeq instance path.
   ``Lean.Grind.Semiring.zero_mul, ``Lean.Grind.Semiring.mul_zero,
   ``Lean.Grind.Semiring.one_mul, ``Lean.Grind.Semiring.mul_one,
   ``Lean.Grind.CommSemiring.mul_comm,
   -- Grind algebra-class axioms (class-generic egg rules): zero/one collapse + comm for
   -- `Lean.Grind.Semiring/CommSemiring` goals (grind's ring propagator floor).
   ``Lean.Grind.Semiring.zero_mul, ``Lean.Grind.Semiring.mul_zero,
   ``Lean.Grind.Semiring.one_mul, ``Lean.Grind.Semiring.mul_one,
   ``Lean.Grind.CommSemiring.mul_comm,
   -- `BEq`/`LawfulBEq` bridging (M11): boolean equality tests collapse to propositional
   -- equality (Iff rules, via the propext path).
   ``beq_iff_eq, ``beq_eq_false_iff_ne]

/-- Versioned inverted index for the grind DB (M15). Each goal queries only theorem postings
for heads it contains instead of rescanning all ~10K theorems. `version` follows declarations
and `attribute [grind]` changes, so local annotations invalidate the index. -/
private structure EMatchDbIndex where
  version : Nat × Nat × Nat
  thms    : Array (Lean.Meta.Grind.Origin × Lean.Meta.Grind.EMatchTheorem)
  byHead  : Std.HashMap Name (Array Nat)
  freq    : Std.HashMap Name Nat

initialize ematchDbIndexCache : IO.Ref (Option EMatchDbIndex) ← IO.mkRef none

private def ematchDbIndex : MetaM EMatchDbIndex := do
  let version ← ematchDbKey
  if let some idx := ← ematchDbIndexCache.get then
    if idx.version == version then return idx
  let thms ← allEMatchTheorems
  let mut byHead : Std.HashMap Name (Array Nat) := {}
  let mut freq : Std.HashMap Name Nat := {}
  for i in [0:thms.size] do
    let (_, thm) := thms[i]!
    for h in (← patSymsOf thm).toList do
      byHead := byHead.insert h ((byHead.getD h #[]).push i)
      freq := freq.insert h ((freq.getD h 0) + 1)
  let idx := { version, thms, byHead, freq }
  ematchDbIndexCache.set (some idx)
  return idx

/-- DB theorem indices sharing a head with the goal, scheduled fairly across matching heads.

Heads are ordered rarest-first, but each head contributes at most one unseen theorem before
any head contributes its next theorem. This keeps the specificity bias while preventing one
moderately rare, high-volume head from consuming the global gather cap. The second component
is the frequency of the head that scheduled the theorem. -/
private def relevantCandidateIndices (knownHeads : NameSet) :
    MetaM (EMatchDbIndex × Array (Nat × Nat)) := do
  let idx ← ematchDbIndex
  let mut heads : Array (Name × Nat) := #[]
  for h in knownHeads.toList do
    unless (idx.byHead.getD h #[]).isEmpty do
      heads := heads.push (h, idx.freq.getD h 1)
  heads := heads.qsort fun a b =>
    a.2 < b.2 || (a.2 == b.2 && a.1.toString < b.1.toString)
  let maxDepth := heads.foldl (fun n (h, _) => max n (idx.byHead.getD h #[]).size) 0
  let mut seen : Std.HashSet Nat := {}
  let mut scheduled : Array (Nat × Nat) := #[]
  for depth in [0:maxDepth] do
    for (h, score) in heads do
      let postings := idx.byHead.getD h #[]
      if depth < postings.size then
        let theoremIdx := postings[depth]!
        unless seen.contains theoremIdx do
          seen := seen.insert theoremIdx
          scheduled := scheduled.push (theoremIdx, score)
  return (idx, scheduled)

/-- One-pass gathering (M15): the goal-relevant equational lemma names, conditional/forward
lemma names, and stored-pattern theorems, from a **single** scan of the ~10K-entry DB (three
separate scans per goal were a measured per-goal cost). -/
def gatherAllRelevant (knownHeads : NameSet) :
    MetaM (List Name × List Name × Array Lean.Meta.Grind.EMatchTheorem) := do
  -- Head-fair, rarity-prioritized candidate order + processing cap (M15): a ubiquitous head (`LE.le`
  -- at mathlib scale) can activate thousands of candidates, and classification (reify) per
  -- candidate is the measured first-gather whnf burn. Score by the rarest goal-shared
  -- pattern head, but take one candidate per active head before taking a second. Process 384
  -- candidates and log truncation (no silent caps).
  let (idx, sorted) ← relevantCandidateIndices knownHeads
  if sorted.size > 384 then
    trace[Egrind]
      "DB gather capped: processing 384 of {sorted.size} candidates (head-fair, rarity-ordered)"
  let mut eqs : Array Name := #[]
  let mut conds : Array Name := #[]
  let mut stored : Array Lean.Meta.Grind.EMatchTheorem := #[]
  let mut seenEq : NameSet := {}
  let mut seenCond : NameSet := {}
  let mut seenStored : Std.HashSet Name := {}
  for (i, _) in sorted.toSubarray 0 (min sorted.size 384) do
    let (origin, thm) := idx.thms[i]!
    let .decl d := origin | continue
    let isEqKind := match thm.kind with
      | .eqLhs _ | .eqRhs _ | .eqBoth _ | .eqBwd => true
      | _ => false
    let relevantKind := isEqKind || (match thm.kind with
      | .fwd | .default _ | .user => true
      | _ => false)
    let reified? ← if relevantKind then reifyLemma d else pure none
    if reified?.isSome && isEqKind then
      unless seenEq.contains d do
        eqs := eqs.push d; seenEq := seenEq.insert d
    if relevantKind && reified?.isNone then
      unless seenCond.contains d do
        conds := conds.push d; seenCond := seenCond.insert d
    -- stored-pattern activation: every pattern head present
    if !thm.patterns.isEmpty then
      let active := thm.patterns.all fun p => match p.getAppFn.constName? with
        | some n => knownHeads.contains n
        | none => false
      if active && reified?.isNone && !seenStored.contains d then
        seenStored := seenStored.insert d
        stored := stored.push thm
  return (eqs.toList, conds.toList, stored)

/-- Is the rendered rule a *structural rearrangement* — both sides apps whose pattern-variable
sets coincide (`append_assoc`, `mul_comm`)? Those install **bidirectionally**: grind's ematch
works modulo the e-graph in both directions, and a one-way assoc rule never creates the
left-associated variant a conclusion pattern needs. The reverse rule replays as the original
lemma with the direction flipped (`!rev` suffix, `applyStep`). -/
def isRearrangement (l r : String) : Bool := Id.run do
  unless l.startsWith "(" && r.startsWith "(" do return false
  let vars (s : String) : List String :=
    ((s.replace "(" " ").replace ")" " ").splitOn " " |>.filter (·.startsWith "?v")
  let lv := (vars l).eraseDups
  let rv := (vars r).eraseDups
  unless lv.length == rv.length && lv.all rv.contains && rv.all lv.contains
    && lv.length > 1 do return false
  -- Assoc-like only: the head symbol NESTS on exactly one side (comm is self-inverse — its
  -- reverse is the same rule renamed, pure cost; measured −4 files at v66 ungated).
  let head (s : String) : String := ((s.drop 1).takeWhile (· != ' ')).toString
  let h := head l
  unless h == head r do return false
  -- Assoc-like: the head nests at a DIFFERENT position on each side (`(H … (H a b) c)` vs
  -- `(H … a (H b c))`). Compared by the character offset of the first nested occurrence —
  -- a both-sides `contains` test excluded assoc itself, and "first child" is the type arg.
  let innerOffset (s : String) : Nat :=
    (((s.drop 1).toString).splitOn ("(" ++ h ++ " ")).head!.length
  let li := innerOffset l
  let ri := innerOffset r
  let lHas := li + 1 < l.length
  let rHas := ri + 1 < r.length
  return (lHas || rHas) && (li != ri)

/-- Goal-relevant `@[grind]` **equational** theorems: those whose kind is equational and whose
declaration shares an application head with the goal — **rarity-ordered** (M15): a theorem's
score is the DB frequency of its rarest goal-shared pattern head, ascending, so callers can
cap the flood a ubiquitous head activates while keeping the specific rules. -/
def gatherGrindEqLemmas (goalSyms : NameSet) : MetaM (List Name) := do
  let (idx, cands) ← relevantCandidateIndices goalSyms
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  for (i, _) in cands do
    let (origin, thm) := idx.thms[i]!
    let baseEq := match thm.kind with
      | .eqLhs _ | .eqRhs _ | .eqBoth _ | .eqBwd => true
      | _ => false
    if let .decl d := origin then
      unless seen.contains d do
        -- `.user` = a `grind_pattern`-declared equation. Reify it into the egg-rule path *only when
        -- it is a rearrangement* (`grind_shelf`'s `self_distrib`), so it installs bidirectionally
        -- and egg fires the direction the goal needs. Gated to rearrangements: adding *every* ambient
        -- `.user` theorem as an egg rule regressed a large-number cutsat perf file (`grind_proof_perf_issue`).
        let include? ← if baseEq then pure true
          else if thm.kind matches .user then
            match ← reifyLemma d with
            | some (_, l, r) => pure (isRearrangement l r)
            | none => pure false
          else pure false
        if include? then
          out := out.push d
          seen := seen.insert d
  return out.toList

/-- Goal-relevant `@[grind]` theorems the **egg-rewrite** path *can't* take — i.e. conditional
equations (`H → l = r`) and forward rules (`→`) — to be E-matched in Lean by the saturation loop
(`Egrind.Saturate`). A theorem qualifies when its kind is equational or forward, it shares an
application head with the goal, and it does **not** reify to a plain unconditional rewrite
(`reifyLemma = none`, i.e. it has a premise or a non-equational conclusion). -/
def gatherGrindMatchLemmas (goalSyms : NameSet) : MetaM (List Name) := do
  let thms ← allEMatchTheorems
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  for (origin, thm) in thms do
    -- Equational, forward, or grind's `default`/`user` pattern kinds — the `reifyLemma = none`
    -- gate below keeps only those the egg-rewrite path can't take (a premise or non-eq
    -- conclusion). `default` is what a bare `@[grind]` on an implication registers as.
    let relevantKind := match thm.kind with
      | .eqLhs _ | .eqRhs _ | .eqBoth _ | .eqBwd | .fwd | .default _ | .user => true
      | _ => false
    if relevantKind then
      if let .decl d := origin then
        unless seen.contains d do
          let patSyms ← patSymsOf thm
          if patSyms.any (goalSyms.contains ·) then
            if (← reifyLemma d).isNone then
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
      if isRearrangement l r then
        rs := rs.push (rn ++ "!rev") r l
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

/-- Built-in conditional equational theorems `∀ xs, H → lhs = rhs`, whose side condition `H` egg
cannot discharge. The saturation loop (`Egrind.Saturate`) E-matches these in Lean each round,
discharging `H` and injecting the ground equation as a fact; goal-relevant `@[grind]` conditional
and forward theorems join them via `gatherGrindMatchLemmas`. -/
def conditionalLemmas : List Name :=
  [``Nat.mul_div_cancel, ``Nat.mul_div_cancel_left, ``Nat.div_mul_cancel,
   -- Truncated `Nat` subtraction (M9): the side condition makes `-` behave; the Nat→Int
   -- bridge deliberately skips `-`-containing facts, so these carry that class.
   ``Nat.sub_add_cancel, ``Nat.succ_pred_eq_of_pos,
   -- ite/dite reduction under a decided condition — the workhorses of the ite-split step
   -- (`egrindCore` asserts `Classical.em c`, splits, and each branch discharges `c`/`¬c`).
   ``if_pos, ``if_neg, ``dif_pos, ``dif_neg]

/-- The fixed-width types the M12 site bridge owns (`Fin`, `UIntN`, `BitVec`, `IntN`). These
must never be destructured/eta-split into their `mk` form: the `⟨val, isLt⟩` spelling
duplicates every bridged fact under a second atom identity and drags the `isLt` proof into
reification. -/
def fixedWidthTypes : List Name :=
  [``Fin, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``BitVec,
   ``Int8, ``Int16, ``Int32, ``Int64, ``ISize]

/-- Every application subterm of the given expressions (E-match search space). -/
partial def collectSubterms (es : Array Expr) : Array Expr := Id.run do
  let mut acc : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  let rec go (e : Expr) (acc : Array Expr) (seen : Std.HashSet Expr) : Array Expr × Std.HashSet Expr := Id.run do
    if seen.contains e then return (acc, seen)
    let mut acc := acc
    let mut seen := seen.insert e
    if e.isApp then
      acc := acc.push e
      for a in e.getAppArgs do
        let (acc', seen') := go a acc seen
        acc := acc'; seen := seen'
    return (acc, seen)
  for e in es do
    let (acc', seen') := go e acc seen
    acc := acc'; seen := seen'
  return acc

/-- Every subterm (constants included) headed by a **constructor**, grouped by inductive. -/
partial def ctorHeadedTerms (es : Array Expr) : MetaM (Std.HashMap Name (Array Expr)) := do
  let env ← getEnv
  let mut acc : Std.HashMap Name (Array Expr) := {}
  let mut seen : Std.HashSet Expr := {}
  let rec go (e : Expr) (acc : Std.HashMap Name (Array Expr)) (seen : Std.HashSet Expr) :
      Std.HashMap Name (Array Expr) × Std.HashSet Expr := Id.run do
    if seen.contains e then return (acc, seen)
    let mut acc := acc
    let mut seen := seen.insert e
    if let .const n _ := e.getAppFn then
      if let some (.ctorInfo ci) := env.find? n then
        acc := acc.insert ci.induct ((acc.getD ci.induct #[]).push e)
    if e.isApp then
      let (a, s) := go e.getAppFn acc seen
      acc := a; seen := s
      for arg in e.getAppArgs do
        let (a, s) := go arg acc seen
        acc := a; seen := s
    return (acc, seen)
  for e in es do
    let (a, s) := go e acc seen
    acc := a; seen := s
  return acc

/-- **Constructor distinctness** (M9): for every pair of known terms headed by *different*
constructors of one inductive, a `noConfusion` disequality — if egg merges them (through
hypotheses/derived facts), that is a refutation. grind gets this from `reduceCtorEqCheap` and
its constructor propagators. Pairs are capped per type; each carries a real proof. -/
def ctorDistinctNeqs (space : Array Expr) : MetaM (Array (Expr × Expr × Expr)) := do
  let groups ← ctorHeadedTerms space
  let mut out : Array (Expr × Expr × Expr) := #[]
  for (_, terms) in groups.toList do
    let terms := terms[0:12].toArray   -- cap the quadratic pairing
    for i in [0:terms.size] do
      for j in [i+1:terms.size] do
        let t1 := terms[i]!
        let t2 := terms[j]!
        let .const c1 _ := t1.getAppFn | continue
        let .const c2 _ := t2.getAppFn | continue
        if c1 == c2 then continue
        let pf? ← try
          if ← isDefEq (← inferType t1) (← inferType t2) then
            let eqTy ← mkEq t1 t2
            let pf ← withLocalDeclD `h eqTy fun h => do
              mkLambdaFVars #[h] (← mkNoConfusion (mkConst ``False) h)
            pure (some pf)
          else pure (none : Option Expr)
        catch _ => pure none
        if let some pf := pf? then
          out := out.push (t1, t2, pf)
  return out

/-- The **nullary sibling constructors** of every inductive already witnessed (by some
constructor) in `es`, built at that witness's type parameters. `b :: l₂ : List β` yields
`@List.nil β`; `some x : Option τ` yields `@Option.none τ`. These ground terms let
`ctorDistinctNeqs` arm the `nil ≠ cons` / `none ≠ some` clash even when the *nil* side never
appears syntactically — it arrives only as an E-matched rule RHS (`List.map_nil : map f [] = []`),
which the plain goal/hypothesis space misses. Bounded: one term per (inductive, type-params). -/
def nullaryCtorSiblings (es : Array Expr) : MetaM (Array Expr) := do
  let env ← getEnv
  let groups ← ctorHeadedTerms es
  let mut out : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  for (indName, terms) in groups.toList do
    let some (.inductInfo iv) := env.find? indName | continue
    let nullary := iv.ctors.filter fun c => match env.find? c with
      | some (.ctorInfo ci) => ci.numFields == 0
      | _ => false
    if nullary.isEmpty then continue
    for t in terms do
      let ty ← try whnf (← inferType t) catch _ => continue
      let .const _ lvls := ty.getAppFn | continue
      let args := ty.getAppArgs
      if args.size < iv.numParams then continue
      let params := args.extract 0 iv.numParams
      for c in nullary do
        let term := mkAppN (Expr.const c lvls) params
        if seen.contains term then continue
        let ok ← try (do let _ ← inferType term; pure true) catch _ => pure false
        if ok then
          seen := seen.insert term
          out := out.push term
  return out

/-- The terms (not just fvars) that `es` **project** — a `.proj` node's structure argument or a
projection-function application's structure argument. Generalizes `Split.projectedFVars` to
arbitrary structure-headed terms (e.g. `f a` in `(f a).1`), for structure-eta over non-variables. -/
partial def projectedTerms (es : Array Expr) : MetaM (Array Expr) := do
  let env ← getEnv
  let mut acc : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  for e in es do
    (acc, seen) ← go env e acc seen
  return acc
where
  push (t : Expr) (acc : Array Expr) (seen : Std.HashSet Expr) : Array Expr × Std.HashSet Expr :=
    if seen.contains t then (acc, seen) else (acc.push t, seen.insert t)
  go (env : Environment) (e : Expr) (acc : Array Expr) (seen : Std.HashSet Expr) :
      MetaM (Array Expr × Std.HashSet Expr) := do
    match e with
    | .proj _ _ b =>
      let (acc, seen) := push b acc seen
      go env b acc seen
    | .app .. =>
      let mut acc := acc; let mut seen := seen
      if let .const n _ := e.getAppFn then
        if let some info := env.getProjectionFnInfo? n then
          let args := e.getAppArgs
          if h : info.numParams < args.size then
            (acc, seen) := push args[info.numParams] acc seen
      (acc, seen) ← go env e.getAppFn acc seen
      for a in e.getAppArgs do
        (acc, seen) ← go env a acc seen
      return (acc, seen)
    | .mdata _ b => go env b acc seen
    | .lam _ t b _ | .forallE _ t b _ =>
      let (acc, seen) ← go env t acc seen
      go env b acc seen
    | .letE _ t v b _ =>
      let (acc, seen) ← go env t acc seen
      let (acc, seen) ← go env v acc seen
      go env b acc seen
    | _ => return (acc, seen)

/-- **Structure eta** (M9): for every projected term `t` of an eligible structure type
(single-constructor, non-recursive, non-class, all fields *data* — never `Fin`/`Subtype`, whose
proof fields must stay packed), the eta identity `t = ⟨t.1, …, t.n⟩`, proved by `rfl` (structures
have definitional eta). Feeding this to egg lets congruence conclude `f a = f b` from the
component equalities `(f a).i = (f b).i` — grind's structure-eta closure. -/
def structEtaFacts (space : Array Expr) : MetaM (Array (String × Expr × Expr × Expr)) := do
  let env ← getEnv
  let heads ← projectedTerms space
  let mut out : Array (String × Expr × Expr × Expr) := #[]
  let mut i := 0
  for t in heads do
    let ty ← try instantiateMVars (← inferType t) catch _ => continue
    let .const sname us := ty.getAppFn | continue
    unless isStructure env sname && !Lean.isClass env sname do continue
    let some (.inductInfo info) := env.find? sname | continue
    unless info.ctors.length == 1 && !info.isRec do continue
    let ctorName := info.ctors.head!
    -- Skip terms already in constructor form (`⟨a, b⟩`): eta is a no-op and would loop.
    if t.getAppFn.isConstOf ctorName then continue
    let some (.ctorInfo cval) := env.find? ctorName | continue
    if cval.numFields == 0 then continue
    let params := ty.getAppArgs
    if params.size != cval.numParams then continue
    let pf? ← try
      -- Build `⟨t.1, …, t.n⟩` and require every field to be *data* (non-proof): a proof field
      -- (Fin/Subtype) must not be split into an opaque atom.
      let fields := (List.range cval.numFields).map (fun j => Expr.proj sname j t)
      let mut allData := true
      for f in fields do
        if ← Meta.isProof f then allData := false
      unless allData do pure ()
      if !allData then pure none else
        let c := mkAppN (mkConst ctorName us) (params ++ fields.toArray)
        let eqTy ← mkEq t c
        let pf ← mkExpectedTypeHint (← mkEqRefl t) eqTy
        Meta.check pf
        pure (some (c, pf))
    catch _ => pure none
    if let some (c, pf) := pf? then
      out := out.push (s!"eta{i}", t, c, pf); i := i + 1
  return out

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
      else if ty.isAppOfArity ``Not 1 then
        -- A general negated proposition `hn : ¬P` refutes through the `P = True` e-class: if
        -- the loop (e.g. a forward instance) establishes `P = True`, the wrapper
        -- `fun h => hn (of_eq_true h) : P = True → False` closes the goal — encoded as the
        -- "disequality" `(P, True)` so the existing refutation path handles it unchanged.
        let p := ty.appArg!
        if ← isProp p then
          let wrapper ← withLocalDeclD `h (← mkEq p (mkConst ``True)) fun h => do
            mkLambdaFVars #[h] (mkApp ldecl.toExpr (← mkAppM ``of_eq_true #[h]))
          facts := { facts with neqs := facts.neqs.push (p, mkConst ``True, wrapper) }
  return facts

end Egrind
