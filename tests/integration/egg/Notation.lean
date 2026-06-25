import Sexp
/-!
# Embedded egglog-style s-expression syntax

`egglog!(…)` parses an s-expression **directly** in Lean — a real syntax category
(`declare_syntax_cat` + `syntax` productions) elaborated by a macro into FFI constructor
calls that build a live Rust `Sexp` object. There is no string to parse at runtime: the Lean
*parser* reads the s-expression, and the *elaborator* turns it into `Sexp.atom`/`Sexp.app2`
applications. The only strings are the atom labels (variable names and operators), which are
inherently strings; the tree structure is Lean syntax.

This is the pattern from `references/cleango` (a clingo DSL), specialised to egglog terms.
-/

open Lean

declare_syntax_cat egglog_term

syntax ident : egglog_term            -- a symbol atom, e.g. `a`
syntax num : egglog_term              -- a numeric atom, e.g. `2`
syntax "(" "+" egglog_term egglog_term ")" : egglog_term
syntax "(" "*" egglog_term egglog_term ")" : egglog_term
syntax "(" "/" egglog_term egglog_term ")" : egglog_term
syntax "(" ident egglog_term* ")" : egglog_term  -- general application `(f a …)`

/-- Elaborate an embedded `egglog_term` into a `term` that builds the corresponding `Sexp`. -/
partial def elabEgglogTerm : TSyntax `egglog_term → MacroM (TSyntax `term)
  | `(egglog_term| $i:ident) => `(Sexp.atom $(quote i.getId.toString))
  | `(egglog_term| $n:num) => `(Sexp.atom $(quote (toString n.getNat)))
  | `(egglog_term| ( + $a $b )) => do `(Sexp.app2 "+" $(← elabEgglogTerm a) $(← elabEgglogTerm b))
  | `(egglog_term| ( * $a $b )) => do `(Sexp.app2 "*" $(← elabEgglogTerm a) $(← elabEgglogTerm b))
  | `(egglog_term| ( / $a $b )) => do `(Sexp.app2 "/" $(← elabEgglogTerm a) $(← elabEgglogTerm b))
  | `(egglog_term| ( $f:ident $args:egglog_term* )) => do
      let op := quote f.getId.toString
      let es ← args.mapM elabEgglogTerm
      match es with
      | #[] => `(Sexp.atom $op)
      | #[x] => `(Sexp.app1 $op $x)
      | #[x, y] => `(Sexp.app2 $op $x $y)
      | _ => Macro.throwErrorAt f "egglog!: function application of arity > 2 is not supported in this demo"
  | _ => Macro.throwUnsupported

/-- `egglog!( <s-expression> )` — build a `Sexp` from embedded egglog syntax. -/
syntax "egglog!" "(" egglog_term ")" : term

macro_rules
  | `(egglog!( $t:egglog_term )) => elabEgglogTerm t
