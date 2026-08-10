import Sexp
import EggProof

def dump (name : String) (lhs rhs : Sexp) : IO Unit := do
  let p := EggProof.run lhs rhs
  IO.println s!"[{name}]  {lhs.render} = {rhs.render}  ->  proven={p.proven}, steps={p.num_steps}"
  if p.proven then
    for i in [0:p.num_steps.toNatClampNeg] do
      IO.println s!"    step {i}: {p.step (Int64.ofNat i)}"

#eval do
  dump "commute" (Sexp.app2 "*" (Sexp.app2 "+" (Sexp.atom "p") (Sexp.atom "q")) (Sexp.atom "1"))
                 (Sexp.app2 "+" (Sexp.atom "q") (Sexp.atom "p"))
  dump "muldiv"  (Sexp.app2 "/" (Sexp.app2 "*" (Sexp.atom "a") (Sexp.atom "2")) (Sexp.atom "2"))
                 (Sexp.atom "a")
  dump "false"   (Sexp.app2 "+" (Sexp.atom "a") (Sexp.atom "1")) (Sexp.atom "a")
