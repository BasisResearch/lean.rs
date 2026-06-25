//! Case study: the real [`egglog`](https://github.com/egraphs-good/egglog) library — egg's
//! Datalog-flavoured successor — driven from Lean, **fully programmatically (zero strings)**.
//!
//! `Egglog.simplify` takes a live Rust `Sexp` (built in Lean via the embedded `egglog!(…)`
//! syntax) and drives egglog entirely through its Rust AST/builder API: the `Math` datatype
//! is declared with `add_sort` + `add_constructor`, the rewrites are real `Command::Rewrite`
//! values over `Expr` patterns, the input is an `Expr` built with `exprs::call`/`int`/`string`
//! (never a program string), saturation runs the ruleset, and extraction returns a structured
//! `TermDag` we walk back into a `Sexp`. No egglog *text* is constructed anywhere.

use egglog::ast::{Action, Command, Expr, Literal, Rewrite, Schema};
use egglog::prelude::{add_constructor, add_ruleset, add_sort, exprs, run_ruleset};
use egglog::{span, CommandOutput, EGraph, Term, TermDag, TermId};

use crate::egg_demo::Sexp;

/// Namespace handle for egglog operations (never instantiated — just carries the methods).
#[derive(crate::LeanType)]
pub struct Egglog;

#[crate::lean_export]
impl Egglog {
    /// Run `e` through egglog and return the simplest equivalent expression as a `Sexp`.
    pub fn simplify(e: &Sexp) -> Sexp {
        let mut egraph = math_egraph();

        // `(let __e <expr>)` — the input as a real egglog `Expr`, not text.
        let expr = sexp_to_expr(e);
        egraph
            .run_program(vec![Command::Action(Action::Let(span!(), "__e".to_owned(), expr))])
            .expect("bind input expression");

        // Saturate: run the ruleset to a small fixpoint.
        for _ in 0..10 {
            run_ruleset(&mut egraph, "rules").expect("run ruleset");
        }

        // `(extract __e)` → a structured `CommandOutput::ExtractBest(TermDag, _, TermId)`.
        let out = egraph
            .run_program(vec![Command::Extract(span!(), exprs::var("__e"), exprs::int(0))])
            .expect("extract");
        out.iter()
            .find_map(|o| match o {
                CommandOutput::ExtractBest(td, _cost, term) => Some(term_to_sexp(td, *term)),
                _ => None,
            })
            .expect("egglog produced an extraction")
    }
}

/// A fresh egglog `EGraph` with the `Math` datatype and arithmetic rewrites, all built via
/// the programmatic API (no egglog source text).
fn math_egraph() -> EGraph {
    let mut e = EGraph::default();
    let math = || "Math".to_owned();
    add_sort(&mut e, "Math").unwrap();
    let con = |e: &mut EGraph, name: &str, input: Vec<&str>| {
        add_constructor(
            e,
            name,
            Schema { input: input.into_iter().map(str::to_owned).collect(), output: math() },
            None,
            false,
        )
        .unwrap();
    };
    con(&mut e, "Num", vec!["i64"]);
    con(&mut e, "Var", vec!["String"]);
    con(&mut e, "Add", vec!["Math", "Math"]);
    con(&mut e, "Mul", vec!["Math", "Math"]);
    con(&mut e, "Div", vec!["Math", "Math"]);

    add_ruleset(&mut e, "rules").unwrap();
    let mut rewrite = |lhs: Expr, rhs: Expr| {
        let rw = Rewrite { span: span!(), lhs, rhs, conditions: vec![], name: String::new() };
        e.run_program(vec![Command::Rewrite("rules".to_owned(), rw, false)]).unwrap();
    };
    let (a, b) = (exprs::var("a"), exprs::var("b"));
    let mul = |x: Expr, y: Expr| exprs::call("Mul", vec![x, y]);
    let add = |x: Expr, y: Expr| exprs::call("Add", vec![x, y]);
    let div = |x: Expr, y: Expr| exprs::call("Div", vec![x, y]);
    let num = |n: i64| exprs::call("Num", vec![exprs::int(n)]);
    rewrite(mul(a.clone(), b.clone()), mul(b.clone(), a.clone())); // commute *
    rewrite(div(mul(a.clone(), b.clone()), b.clone()), a.clone()); // (a*b)/b => a
    rewrite(add(a.clone(), num(0)), a.clone()); // a+0 => a
    rewrite(mul(a.clone(), num(1)), a.clone()); // a*1 => a
    e
}

/// Encode a `Sexp` into a real egglog `Expr` over the `Math` datatype — built programmatically.
fn sexp_to_expr(s: &Sexp) -> Expr {
    match s {
        Sexp::Atom(a) => match a.parse::<i64>() {
            Ok(n) => exprs::call("Num", vec![exprs::int(n)]),
            Err(_) => exprs::call("Var", vec![exprs::string(a)]),
        },
        Sexp::App(op, args) => {
            let con = match op.as_str() {
                "+" => "Add",
                "*" => "Mul",
                "/" => "Div",
                other => other,
            };
            exprs::call(con, args.iter().map(sexp_to_expr).collect())
        }
    }
}

/// Walk egglog's extracted `TermDag` back into a `Sexp`, undoing the `Math` encoding.
fn term_to_sexp(td: &TermDag, id: TermId) -> Sexp {
    match td.get(id) {
        Term::Lit(Literal::Int(n)) => Sexp::Atom(n.to_string()),
        Term::Lit(Literal::String(s)) => Sexp::Atom(s.clone()),
        Term::Lit(other) => Sexp::Atom(format!("{other}")),
        Term::Var(v) => Sexp::Atom(v.clone()),
        Term::App(op, args) => match (op.as_str(), args.as_slice()) {
            ("Num", [c]) | ("Var", [c]) => term_to_sexp(td, *c),
            _ => {
                let sym = match op.as_str() {
                    "Add" => "+",
                    "Mul" => "*",
                    "Div" => "/",
                    other => other,
                };
                Sexp::App(sym.to_string(), args.iter().map(|&c| term_to_sexp(td, c)).collect())
            }
        },
    }
}
