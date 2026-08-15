//! egrind's egg core, driven from the Lean tactic over the FFI (see
//! `experiments/EGRIND_PLAN.md`, M1). Where `egg_demo` proved the FFI on a fixed one-shot
//! `EggProof`, this module exposes what proof *reconstruction* needs: egg's explanation as a
//! **structured, walkable chain** rather than flat strings.
//!
//! For each step of an equality proof, egg's `FlatTerm` carries the whole term tree with the
//! rewritten node marked by a `forward_rule`/`backward_rule`. We surface, per step: the full
//! term (as a `Sexp` the Lean side already knows how to walk), the rule name, the direction,
//! and the **path** to the rewrite site. That is exactly enough for Lean to build a
//! congruence-addressed, kernel-checked rewrite at the site and compose the chain with
//! `Eq.trans` — the soundness path FINDINGS/E3 anticipated.

use std::cell::RefCell;
use std::collections::HashMap;

use egg::{
    CostFunction, EGraph as EggEGraph, Explanation, Extractor, Id, Language, Pattern, Rewrite,
    Runner, SymbolLang,
};

/// Extraction cost preferring **ground** terms: goal atoms (`a<n>`, opaque leaves standing for
/// free variables) cost more than literals/constants, so a class holding both `a &&& b` and
/// `3 &&& 6` extracts the closed form — which the Lean side can then *evaluate* (M13's
/// ground-term evaluation needs the closed member to surface as the representative).
struct GroundPreferring;
impl CostFunction<SymbolLang> for GroundPreferring {
    type Cost = usize;
    fn cost<C>(&mut self, enode: &SymbolLang, mut costs: C) -> usize
    where
        C: FnMut(Id) -> usize,
    {
        let op = enode.op.as_str();
        let is_atom = op.len() > 1
            && op.starts_with('a')
            && op[1..].chars().all(|c| c.is_ascii_digit());
        // Recursor-adjacent internals (foldr/rec/matchers) are definitional unfoldings of
        // surface operators; extracting them poisons instantiation spelling (a pattern
        // instance built from a `foldr` repr never congruence-merges with the goal's `++`).
        let seg = op.rsplit('.').next().unwrap_or(op);
        let internal = matches!(
            seg,
            "foldr" | "foldl" | "rec" | "brecOn" | "casesOn" | "below" | "ibelow"
        ) || seg.starts_with("match_");
        let base = if is_atom { 4 } else if internal { 16 } else { 1 };
        enode.children().iter().fold(base, |acc, c| acc + costs(*c))
    }
}

use crate::egg_demo::{arith_rules, Sexp};

/// A set of rewrite rules built **dynamically** from Lean, each a `(name, lhs, rhs)` triple of
/// egg pattern strings (e.g. `("Nat.add_comm", "(HAdd.hAdd ?a ?b)", "(HAdd.hAdd ?b ?a)")`). The
/// Lean side reifies grind's equational theorems into these; the `name` is the theorem's key,
/// which egg echoes in the explanation so reconstruction can map each step back to its lemma.
/// Patterns are kept as strings and parsed at `prove_with` time — a rule that fails to parse is
/// skipped (fewer rules is sound: egrind proves fewer goals, never a wrong one).
#[derive(Clone, crate::LeanType)]
pub struct RuleSet {
    rules: Vec<(String, String, String)>,
}

#[crate::lean_export]
impl RuleSet {
    /// `RuleSet.empty : RuleSet`
    pub fn empty() -> RuleSet {
        RuleSet { rules: Vec::new() }
    }
    /// `RuleSet.push (self) (name lhs rhs : String) : RuleSet` — a new set with one more rule.
    pub fn push(&self, name: String, lhs: String, rhs: String) -> RuleSet {
        let mut rules = self.rules.clone();
        rules.push((name, lhs, rhs));
        RuleSet { rules }
    }
    /// `RuleSet.len (self) : Int64`
    pub fn len(&self) -> i64 {
        self.rules.len() as i64
    }
}

impl RuleSet {
    /// Build egg rewrites from the stored triples, skipping any that fail to parse.
    fn to_rewrites(&self) -> Vec<Rewrite<SymbolLang, ()>> {
        self.rules
            .iter()
            .filter_map(|(name, lhs, rhs)| {
                let lp: Pattern<SymbolLang> = lhs.parse().ok()?;
                let rp: Pattern<SymbolLang> = rhs.parse().ok()?;
                Rewrite::new(name.clone(), lp, rp).ok()
            })
            .collect()
    }
}

/// One step of a reconstructed equality proof. `term` is the full term *after* this step's
/// rewrite; `rule`/`forward` name the rewrite (empty rule for the initial step); `path` is the
/// child-index route from the term root to the rewritten node (empty = root).
struct Step {
    term: Sexp,
    rule: String,
    forward: bool,
    path: Vec<usize>,
}

/// A proof that two s-expressions are equal, exposed to Lean as a **structured** explanation:
/// the ordered chain of single-rule rewrite steps, each locating its rewrite site. Held as a
/// handle; the Lean reconstructor walks it to a kernel-checked proof.
#[derive(crate::LeanType)]
pub struct EggExpl {
    equal: bool,
    steps: Vec<Step>,
}

/// Walk a `FlatTerm` into a plain `Sexp` (dropping annotations — the term shape only).
fn flat_to_sexp(ft: &egg::FlatTerm<SymbolLang>) -> Sexp {
    let op = ft.node.to_string();
    if ft.children.is_empty() {
        Sexp::Atom(op)
    } else {
        Sexp::App(op, ft.children.iter().map(flat_to_sexp).collect())
    }
}

/// Find the single node carrying a rule annotation and return `(path, rule_name, forward)`.
/// egg emits exactly one rewrite per flat step, so the first annotated node is the site.
fn find_site(ft: &egg::FlatTerm<SymbolLang>) -> Option<(Vec<usize>, String, bool)> {
    fn go(
        ft: &egg::FlatTerm<SymbolLang>,
        path: &mut Vec<usize>,
    ) -> Option<(Vec<usize>, String, bool)> {
        if let Some(r) = &ft.forward_rule {
            return Some((path.clone(), r.to_string(), true));
        }
        if let Some(r) = &ft.backward_rule {
            return Some((path.clone(), r.to_string(), false));
        }
        for (i, c) in ft.children.iter().enumerate() {
            path.push(i);
            if let Some(hit) = go(c, path) {
                return Some(hit);
            }
            path.pop();
        }
        None
    }
    let mut path = Vec::new();
    go(ft, &mut path)
}

/// Turn egg's `Explanation` into our structured `Step` chain: one entry per flat step, each
/// carrying the full term, the rule that rewrote the previous step, its direction, and the path
/// to the rewrite site. Shared by the one-shot `prove_with_rules` and the incremental `EGraph`.
fn steps_of_explanation(expl: &mut Explanation<SymbolLang>) -> Vec<Step> {
    expl.make_flat_explanation()
        .iter()
        .map(|ft| {
            let (path, rule, forward) =
                find_site(ft).unwrap_or_else(|| (Vec::new(), String::new(), true));
            Step { term: flat_to_sexp(ft), rule, forward, path }
        })
        .collect()
}

/// Add both sides to one e-graph, saturate with `rules`, and extract egg's structured
/// explanation of why they are equal (empty if egg can't prove it).
fn prove_with_rules(lhs: &Sexp, rhs: &Sexp, rules: &[Rewrite<SymbolLang, ()>]) -> EggExpl {
    let a = lhs.to_recexpr();
    let b = rhs.to_recexpr();
    let mut runner =
        Runner::default().with_explanations_enabled().with_expr(&a).with_expr(&b).run(rules);
    let (ra, rb) = (runner.roots[0], runner.roots[1]);
    let equal = runner.egraph.find(ra) == runner.egraph.find(rb);
    if !equal {
        return EggExpl { equal: false, steps: Vec::new() };
    }
    let mut expl = runner.explain_equivalence(&a, &b);
    EggExpl { equal, steps: steps_of_explanation(&mut expl) }
}

#[crate::lean_export]
impl EggExpl {
    /// Prove `lhs = rhs` under the fixed arithmetic rules and capture egg's structured
    /// explanation (both sides go into one e-graph — the only correct equivalence test).
    pub fn prove(lhs: &Sexp, rhs: &Sexp) -> EggExpl {
        prove_with_rules(lhs, rhs, &arith_rules())
    }

    /// Prove `lhs = rhs` under a **dynamically supplied** rule set (grind's equational theorems,
    /// reified into egg patterns on the Lean side). Each explanation step names the rule it
    /// used, so reconstruction can map it back to the originating grind theorem.
    pub fn prove_with(lhs: &Sexp, rhs: &Sexp, rules: &RuleSet) -> EggExpl {
        prove_with_rules(lhs, rhs, &rules.to_rewrites())
    }

    /// Did egg prove the two sides equal?
    pub fn proven(&self) -> bool {
        self.equal
    }

    /// Number of steps in the explanation chain (0 if unproven). Step 0 is the starting term
    /// (no rule); steps 1.. each apply one rule.
    pub fn num_steps(&self) -> i64 {
        self.steps.len() as i64
    }

    /// The full term at step `i`, as a `Sexp` (walked on the Lean side, then mapped back to a
    /// Lean `Expr` via the reifier's inverse table).
    pub fn step_term(&self, i: i64) -> Sexp {
        self.steps.get(i as usize).map(|s| s.term.clone()).unwrap_or(Sexp::Atom(String::new()))
    }

    /// The rule that rewrote step `i-1` into step `i` (empty for `i = 0`).
    pub fn step_rule(&self, i: i64) -> String {
        self.steps.get(i as usize).map(|s| s.rule.clone()).unwrap_or_default()
    }

    /// Whether step `i`'s rule was applied forward (LHS→RHS) vs backward.
    pub fn step_forward(&self, i: i64) -> bool {
        self.steps.get(i as usize).map(|s| s.forward).unwrap_or(true)
    }

    /// The path to step `i`'s rewrite site: child indices from the root, `/`-separated
    /// (empty string = the whole term). Parsed on the Lean side to navigate the `Expr`.
    pub fn step_path(&self, i: i64) -> String {
        self.steps
            .get(i as usize)
            .map(|s| s.path.iter().map(|n| n.to_string()).collect::<Vec<_>>().join("/"))
            .unwrap_or_default()
    }
}

/// An **incremental, driveable e-graph** (`experiments/EGRIND_PLAN.md`, M1's "incremental
/// e-graph handle", the substrate M2's saturating in-loop E-matching plugs into). Where
/// `EggExpl::prove_with` is one-shot — build a fresh e-graph from two terms, saturate, read the
/// answer — this handle persists across the Lean saturation loop: the loop adds terms, asserts
/// named ground facts (each backed by a real Lean proof), saturates with the static equational
/// rules, tests e-class equality to decide closure and to fire the next round's matches, and
/// pulls a structured explanation for any proven pair.
///
/// Held by Lean as a handle with **interior mutability** (`#[lean_io]` methods over a `RefCell`):
/// the elaborator is single-threaded and every FFI call borrows for its own duration, so the
/// e-graph is mutated in place without a functional copy per operation (that coarse-grained,
/// batch-friendly interface is also what M4 needs for FFI-hot-path performance).
#[derive(crate::LeanType)]
pub struct EGraph {
    inner: RefCell<EGraphInner>,
}

struct EGraphInner {
    egraph: EggEGraph<SymbolLang, ()>,
    /// Static equational rewrites (grind's equational theorems, reified), applied by `saturate`.
    rules: Vec<Rewrite<SymbolLang, ()>>,
    /// Ground **fact** rewrites (`name: lhs => rhs`, no variables) from hypotheses and E-match
    /// instances. Kept apart from `rules` so `set_rules` can refresh the static set without
    /// dropping the accumulated facts. Expressed as directed ground rewrites rather than
    /// `union_trusted`, so their explanation steps reconstruct on the proven M1 rule path (a
    /// `union_trusted` jump has no single rewrite site for reconstruction to replay).
    facts: Vec<Rewrite<SymbolLang, ()>>,
    /// Last representative returned by `class_reprs_delta`, keyed by canonical e-class id.
    /// A representative is emitted again when extraction chooses a different term for the
    /// class. The cache is observational only; it never affects e-graph saturation.
    last_class_reprs: HashMap<Id, String>,
}

impl EGraphInner {
    fn fresh_egraph() -> EggEGraph<SymbolLang, ()> {
        EggEGraph::new(()).with_explanations_enabled()
    }
}

#[crate::lean_export]
impl EGraph {
    /// `EGraph.new : IO EGraph` — a fresh e-graph, explanations enabled (required for proof
    /// reconstruction), no rules yet. **Effectful on purpose:** the handle owns mutable interior
    /// state, so the constructor must run per call — a pure nullary constructor would be floated
    /// to a shared CAF and every `EGraph.new` would alias one e-graph.
    #[lean_io]
    pub fn new() -> EGraph {
        EGraph {
            inner: RefCell::new(EGraphInner {
                egraph: EGraphInner::fresh_egraph(),
                rules: Vec::new(),
                facts: Vec::new(),
                last_class_reprs: HashMap::new(),
            }),
        }
    }

    /// Set the static equational rewrite set (reified grind/`@[grind]` equations). Replaces any
    /// prior set; `saturate` runs exactly these to fixpoint.
    #[lean_io]
    pub fn set_rules(&self, rules: &RuleSet) {
        self.inner.borrow_mut().rules = rules.to_rewrites();
    }

    /// Add a term to the e-graph so the rules can rewrite it and equalities can be read off it.
    /// Idempotent (egg deduplicates by e-node).
    #[lean_io]
    pub fn add(&self, e: &Sexp) {
        self.inner.borrow_mut().egraph.add_expr(&e.to_recexpr());
    }

    /// Assert a **named ground fact** `lhs = rhs` (a hypothesis or an E-match instance) as a
    /// directed ground rewrite `name: lhs => rhs`. The `name` is the rule label egg echoes in
    /// explanations, so reconstruction maps the step back to that fact's Lean proof. A fact that
    /// fails to parse as a ground pattern is dropped (fewer facts is sound — egrind proves fewer
    /// goals, never a wrong one).
    #[lean_io]
    pub fn assert(&self, name: String, lhs: &Sexp, rhs: &Sexp) {
        let mut inner = self.inner.borrow_mut();
        inner.egraph.add_expr(&lhs.to_recexpr());
        let lp: Result<Pattern<SymbolLang>, _> = lhs.render().parse();
        let rp: Result<Pattern<SymbolLang>, _> = rhs.render().parse();
        if let (Ok(lp), Ok(rp)) = (lp, rp) {
            if let Ok(rw) = Rewrite::new(name, lp, rp) {
                inner.facts.push(rw);
            }
        }
    }

    /// Run the static equational rules **and** the accumulated ground facts to fixpoint (or egg's
    /// default iteration/node/time caps — the M4 runaway guards) on the current e-graph, in place.
    #[lean_io]
    pub fn saturate(&self) {
        self.saturate_with(0, 0, 0);
    }

    /// The best (smallest, by `AstSize`) representative term of **every e-class**, one per
    /// line. This is the inverse-reification surface for e-class E-matching (M7c): the Lean
    /// side parses each line back into an `Expr` over the shared atom table, so E-matching can
    /// trigger on terms that exist only *inside* the e-graph (egg-derived, e.g. through
    /// congruence), not just on goal/hypothesis subterms.
    #[lean_io]
    pub fn class_reprs(&self) -> String {
        let inner = self.inner.borrow();
        let extractor = Extractor::new(&inner.egraph, GroundPreferring);
        let mut out = String::new();
        for class in inner.egraph.classes() {
            let (_, best) = extractor.find_best(class.id);
            out.push_str(&best.to_string());
            out.push('\n');
        }
        out
    }

    /// Representatives that are new or changed since the preceding call. This preserves
    /// `class_reprs`' extraction semantics while avoiding repeated Lean-side parsing, type
    /// checking, and ground evaluation of stable classes on every saturation round.
    #[lean_io]
    pub fn class_reprs_delta(&self) -> String {
        let mut inner = self.inner.borrow_mut();
        let EGraphInner {
            egraph,
            last_class_reprs,
            ..
        } = &mut *inner;
        let extractor = Extractor::new(egraph, GroundPreferring);
        let mut current = HashMap::with_capacity(egraph.number_of_classes());
        let mut out = String::new();
        for class in egraph.classes() {
            let (_, best) = extractor.find_best(class.id);
            let rendered = best.to_string();
            if last_class_reprs.get(&class.id) != Some(&rendered) {
                out.push_str(&rendered);
                out.push('\n');
            }
            current.insert(class.id, rendered);
        }
        *last_class_reprs = current;
        out
    }

    /// **E-class E-matching** (M7c): search an egg pattern against the live e-graph with egg's
    /// own `Pattern::search` — matching *inside* e-classes, where a trigger like `f (g ?n)`
    /// exists only as an e-node spanning two classes and no term-level subterm scan can see it.
    /// One line per substitution; per line, tab-separated `?var <best-repr-sexp>` fields (the
    /// matched variable's e-class extracted by `AstSize`). An unparsable pattern yields "".
    #[lean_io]
    pub fn search_pattern(&self, pat: String) -> String {
        use egg::Searcher;
        let inner = self.inner.borrow();
        let parsed: Result<Pattern<SymbolLang>, _> = pat.parse();
        let Ok(parsed) = parsed else { return String::new() };
        let extractor = Extractor::new(&inner.egraph, GroundPreferring);
        let mut vars = parsed.vars();
        vars.sort();
        let mut out = String::new();
        for m in parsed.search(&inner.egraph) {
            for sub in &m.substs {
                // First field: the matched e-class (`#<id>`) — lets the Lean side group
                // matches that egg has *merged* (the injectivity propagator needs pairs of
                // `f ?x` matches within one class).
                out.push_str(&format!("#{}", m.eclass));
                for v in &vars {
                    out.push('\t');
                    let (_, best) = extractor.find_best(sub[*v]);
                    out.push_str(&format!("{} {}", v, best));
                }
                out.push('\n');
            }
        }
        out
    }

    /// As `saturate`, but with explicit egg runaway caps surfaced as `egrind` tactic options
    /// (M4). Each of `iters` (iteration limit), `nodes` (e-node limit), `seconds` (wall-clock
    /// limit) overrides egg's `Runner` default when **positive**; a non-positive value keeps
    /// egg's default for that dimension. Tighter caps are always sound — egg saturates less, so
    /// egrind proves fewer goals, never a wrong one.
    #[lean_io]
    pub fn saturate_with(&self, iters: i64, nodes: i64, seconds: i64) {
        let mut inner = self.inner.borrow_mut();
        let EGraphInner {
            egraph,
            rules,
            facts,
            last_class_reprs,
        } = &mut *inner;
        let taken = std::mem::replace(egraph, EGraphInner::fresh_egraph());
        // M4 elab-time panic-safety: `Runner::run` bounds work by the iteration/node/time caps
        // (egg's defaults, or the overrides below — the runaway guard), but egg internals could
        // still `panic!` on pathological input. Catch it at this FFI boundary so a panic *degrades*
        // to the fresh (empty) e-graph left by the `replace` above — `are_equal` then returns
        // `false` and the tactic fails cleanly — instead of unwinding across the C ABI into the
        // Lean elaborator and aborting compilation. (`AssertUnwindSafe`: on panic the borrow is
        // dropped and the handle's only observable state is the empty e-graph, so there is no
        // broken invariant to witness.)
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut runner = Runner::default().with_egraph(taken);
            if iters > 0 {
                runner = runner.with_iter_limit(iters as usize);
            }
            if nodes > 0 {
                runner = runner.with_node_limit(nodes as usize);
            }
            if seconds > 0 {
                runner = runner.with_time_limit(std::time::Duration::from_secs(seconds as u64));
            }
            runner.run(rules.iter().chain(facts.iter())).egraph
        }));
        if let Ok(eg) = result {
            *egraph = eg;
        } else {
            // A later successful run may reuse e-class ids in the fresh graph. Do not let
            // representatives from the discarded graph suppress their first delta.
            last_class_reprs.clear();
        }
    }

    /// Are `a` and `b` in the same e-class now? Adds them if absent and rebuilds congruence
    /// first, so it is safe to call after a batch of `assert`s without a `saturate`.
    #[lean_io]
    pub fn are_equal(&self, a: &Sexp, b: &Sexp) -> bool {
        let mut inner = self.inner.borrow_mut();
        let ia = inner.egraph.add_expr(&a.to_recexpr());
        let ib = inner.egraph.add_expr(&b.to_recexpr());
        inner.egraph.rebuild();
        inner.egraph.find(ia) == inner.egraph.find(ib)
    }

    /// egg's structured explanation of why `a = b` (empty/`equal=false` if they are not in the
    /// same e-class). The Lean reconstructor replays it onto the real goal term.
    #[lean_io]
    pub fn explain(&self, a: &Sexp, b: &Sexp) -> EggExpl {
        let mut inner = self.inner.borrow_mut();
        let ra = a.to_recexpr();
        let rb = b.to_recexpr();
        let ia = inner.egraph.add_expr(&ra);
        let ib = inner.egraph.add_expr(&rb);
        inner.egraph.rebuild();
        if inner.egraph.find(ia) != inner.egraph.find(ib) {
            return EggExpl { equal: false, steps: Vec::new() };
        }
        let mut expl = inner.egraph.explain_equivalence(&ra, &rb);
        EggExpl { equal: true, steps: steps_of_explanation(&mut expl) }
    }
}
