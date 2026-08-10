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

use egg::{Pattern, Rewrite, Runner, SymbolLang};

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
    let steps = expl
        .make_flat_explanation()
        .iter()
        .map(|ft| {
            let (path, rule, forward) =
                find_site(ft).unwrap_or_else(|| (Vec::new(), String::new(), true));
            Step { term: flat_to_sexp(ft), rule, forward, path }
        })
        .collect();
    EggExpl { equal, steps }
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
