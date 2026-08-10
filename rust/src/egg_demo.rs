//! Case study: the real [`egg`](https://docs.rs/egg) e-graph / equality-saturation library,
//! driven from Lean through **structured s-expressions** — not strings.
//!
//! `Sexp` is a live Rust object (an atom or an application `(op arg…)`) held by Lean as a
//! handle. Lean *builds* an expression structurally with `Sexp.atom`/`Sexp.app2` (the only
//! strings are atom labels — variable names and operators), sends that runtime object to
//! `EggRun.run`, which converts it to egg's `RecExpr`, runs the rewrite rules, and extracts
//! the simplest equivalent expression. The result comes back as a `Sexp` the Lean side
//! *walks* via its API (`is_atom`/`head`/`arity`/`arg`) to read off the s-expression
//! encoding — real Rust objects in and out, no string round-trip.
//!
//! This exercises the whole FFI on a non-trivial third-party crate, including **handle
//! parameters** (`app2 (a b : @& Sexp)`) and handle-returning methods.

use egg::{rewrite as rw, AstSize, EGraph, Extractor, Id, RecExpr, Rewrite, Runner, SymbolLang};

/// An s-expression: an atom (symbol) or an application `(op arg…)`. Built + inspected from
/// Lean as an opaque handle; converted to/from egg's `RecExpr` with egg's own API.
#[derive(Clone, crate::LeanType)]
pub enum Sexp {
    Atom(String),
    App(String, Vec<Sexp>),
}

#[crate::lean_export]
impl Sexp {
    /// `Sexp.atom (s : String) : Sexp`
    pub fn atom(s: String) -> Sexp {
        Sexp::Atom(s)
    }
    /// `Sexp.app1 (op : String) (a : @& Sexp) : Sexp` — `(op a)`.
    pub fn app1(op: String, a: &Sexp) -> Sexp {
        Sexp::App(op, vec![a.clone()])
    }
    /// `Sexp.app2 (op : String) (a b : @& Sexp) : Sexp` — `(op a b)`.
    pub fn app2(op: String, a: &Sexp, b: &Sexp) -> Sexp {
        Sexp::App(op, vec![a.clone(), b.clone()])
    }
    /// `Sexp.mk_app (op : String) : Sexp` — an application `(op)` with no arguments yet; grow it
    /// with `push_arg`. Together they build an **n-ary** node (egg's `SymbolLang` is n-ary),
    /// which the FFI's fixed-arity `app1`/`app2` can't express.
    pub fn mk_app(op: String) -> Sexp {
        Sexp::App(op, Vec::new())
    }
    /// `Sexp.push_arg (self : @& Sexp) (a : @& Sexp) : Sexp` — a copy with `a` appended as the
    /// next argument (functional; leaves `self` untouched).
    pub fn push_arg(&self, a: &Sexp) -> Sexp {
        match self {
            Sexp::App(op, args) => {
                let mut args = args.clone();
                args.push(a.clone());
                Sexp::App(op.clone(), args)
            }
            Sexp::Atom(_) => self.clone(),
        }
    }
    /// `Sexp.is_atom (self : @& Sexp) : Bool`
    pub fn is_atom(&self) -> bool {
        matches!(self, Sexp::Atom(_))
    }
    /// `Sexp.head (self : @& Sexp) : String` — the atom symbol, or the application operator.
    pub fn head(&self) -> String {
        match self {
            Sexp::Atom(s) => s.clone(),
            Sexp::App(op, _) => op.clone(),
        }
    }
    /// `Sexp.arity (self : @& Sexp) : Int64` — number of arguments (0 for an atom).
    pub fn arity(&self) -> i64 {
        match self {
            Sexp::Atom(_) => 0,
            Sexp::App(_, args) => args.len() as i64,
        }
    }
    /// `Sexp.arg (self : @& Sexp) (i : Int64) : Sexp` — the i-th argument (as a fresh handle).
    pub fn arg(&self, i: i64) -> Sexp {
        match self {
            Sexp::App(_, args) => args[i as usize].clone(),
            Sexp::Atom(_) => Sexp::Atom(String::new()),
        }
    }
    /// `Sexp.render (self : @& Sexp) : String` — pretty form (display only).
    pub fn render(&self) -> String {
        match self {
            Sexp::Atom(s) => s.clone(),
            Sexp::App(op, args) => {
                let inner: Vec<String> = args.iter().map(Sexp::render).collect();
                format!("({} {})", op, inner.join(" "))
            }
        }
    }
}

impl Sexp {
    /// Build an egg `RecExpr` from this s-expression (egg's bottom-up `add` API).
    pub(crate) fn to_recexpr(&self) -> RecExpr<SymbolLang> {
        fn go(s: &Sexp, expr: &mut RecExpr<SymbolLang>) -> Id {
            match s {
                Sexp::Atom(a) => expr.add(SymbolLang::leaf(a.as_str())),
                Sexp::App(op, args) => {
                    let ids: Vec<Id> = args.iter().map(|c| go(c, expr)).collect();
                    expr.add(SymbolLang::new(op.as_str(), ids))
                }
            }
        }
        let mut expr = RecExpr::default();
        go(self, &mut expr);
        expr
    }

    /// Read an egg `RecExpr` back into an s-expression (walking via egg's node API).
    pub(crate) fn from_recexpr(expr: &RecExpr<SymbolLang>) -> Sexp {
        fn go(nodes: &[SymbolLang], id: Id) -> Sexp {
            let n = &nodes[usize::from(id)];
            let op = n.op.to_string();
            if n.children.is_empty() {
                Sexp::Atom(op)
            } else {
                Sexp::App(op, n.children.iter().map(|&c| go(nodes, c)).collect())
            }
        }
        let nodes = expr.as_ref();
        go(nodes, Id::from(nodes.len() - 1))
    }
}

/// The fixed arithmetic rewrite rule set, shared by extraction (`EggRun`) and proof
/// (`EggProof`). Each `rw!` name is the label egg attaches to a rewrite step in an
/// explanation, so these names are exactly what a Lean proof-reconstructor keys off.
pub(crate) fn arith_rules() -> Vec<Rewrite<SymbolLang, ()>> {
    vec![
        rw!("commute-mul"; "(* ?a ?b)" => "(* ?b ?a)"),
        rw!("commute-add"; "(+ ?a ?b)" => "(+ ?b ?a)"),
        rw!("mul-div";     "(/ (* ?a ?b) ?b)" => "?a"),
        rw!("add-0";       "(+ ?a 0)" => "?a"),
        rw!("mul-1";       "(* ?a 1)" => "?a"),
    ]
}

/// A proof attempt that two s-expressions are equal under the arithmetic rules. Both sides go
/// into **one** e-graph (the only correct equivalence test — extraction-and-compare misses
/// commutativity), and when they unify we capture egg's *explanation*: the ordered chain of
/// rewrite steps. That chain is the raw material a tactic turns into a checked Lean proof.
/// Held by Lean as a handle.
#[derive(crate::LeanType)]
pub struct EggProof {
    equal: bool,
    /// egg's flat explanation, one rendered term per step; adjacent terms differ by one rule.
    step_strs: Vec<String>,
    /// egg's full flat-string explanation (all steps, with the rule annotations inline).
    flat_str: String,
}

#[crate::lean_export]
impl EggProof {
    /// Add `lhs` and `rhs` to one e-graph, saturate, and test e-class equality. On success,
    /// extract egg's explanation of *why* they are equal.
    pub fn run(lhs: &Sexp, rhs: &Sexp) -> EggProof {
        let a = lhs.to_recexpr();
        let b = rhs.to_recexpr();
        let mut runner = Runner::default()
            .with_explanations_enabled()
            .with_expr(&a)
            .with_expr(&b)
            .run(&arith_rules());
        let (ra, rb) = (runner.roots[0], runner.roots[1]);
        let equal = runner.egraph.find(ra) == runner.egraph.find(rb);
        let (step_strs, flat_str) = if equal {
            let mut expl = runner.explain_equivalence(&a, &b);
            (expl.get_flat_strings(), expl.get_flat_string())
        } else {
            (Vec::new(), String::new())
        };
        EggProof { equal, step_strs, flat_str }
    }

    /// Did egg prove `lhs = rhs` (do they land in the same e-class)?
    pub fn proven(&self) -> bool {
        self.equal
    }

    /// Number of terms in the explanation chain (0 if unproven).
    pub fn num_steps(&self) -> i64 {
        self.step_strs.len() as i64
    }

    /// The i-th term in the explanation chain, rendered with its rule annotation.
    pub fn step(&self, i: i64) -> String {
        self.step_strs.get(i as usize).cloned().unwrap_or_default()
    }

    /// The full flat-string explanation (all steps at once).
    pub fn flat(&self) -> String {
        self.flat_str.clone()
    }
}

/// A saturated e-graph for a given expression (a real `egg::EGraph`), held by Lean.
#[derive(crate::LeanType)]
pub struct EggRun {
    egraph: EGraph<SymbolLang, ()>,
    root: Id,
}

#[crate::lean_export]
impl EggRun {
    /// Build an e-graph from the structured expression `e` and run equality saturation with
    /// a fixed arithmetic rule set (the rules live in Rust). `e` is a real runtime object.
    pub fn run(e: &Sexp) -> EggRun {
        let start = e.to_recexpr();
        let runner = Runner::default().with_expr(&start).run(&arith_rules());
        let root = runner.roots[0];
        EggRun { egraph: runner.egraph, root }
    }

    /// Number of e-classes in the saturated e-graph.
    pub fn num_classes(&self) -> i64 {
        self.egraph.number_of_classes() as i64
    }

    /// Total number of e-nodes in the saturated e-graph.
    pub fn num_nodes(&self) -> i64 {
        self.egraph.total_number_of_nodes() as i64
    }

    /// Extract the simplest equivalent expression as a structured `Sexp` (a runtime object,
    /// walked on the Lean side). egg extracts a `RecExpr`; we re-encode it via its API.
    pub fn best(&self) -> Sexp {
        let extractor = Extractor::new(&self.egraph, AstSize);
        let (_cost, expr) = extractor.find_best(self.root);
        Sexp::from_recexpr(&expr)
    }
}
