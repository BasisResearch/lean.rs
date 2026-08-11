#!/bin/zsh
# egrind cutsat vendoring transform. Base edits (module keywords, traces->pure(), namespace + Arith
# import-path retargeting, GrindM->GoalM) + rename ONLY the Int.Linear.Poly methods cutsat itself
# re-defines (append 'C') so they don't clash with grind's identically-named public methods (loaded
# via import Lean). Does NOT apply the CommRing/Linarith renames nor denoteExpr->denoteE — cutsat's
# Int.Linear.Poly shares those names with Init-pure methods; its CommRing-bridge calls are hand-fixed.
src="$1"
awk '!/^module$/ && !/^prelude$/ && !/^public section$/' "$src" \
 | perl -pe 's/^(\s*)trace(_goal)?\[[^\]]*\].*$/${1}pure ()/' \
 | perl -pe '
   s/^public import /import /;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.CommRing/Egrind.Grind.Arith.CommRing/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.Cutsat/Egrind.Grind.Arith.Cutsat/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.Util/Egrind.Grind.Arith.Util/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.EvalNum/Egrind.Grind.Arith.EvalNum/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.Insts/Egrind.Grind.Arith.Insts/g;
   s/Lean\.Meta\.Grind\.Arith\.CommRing/Egrind.Grind.Arith.CommRing/g;
   s/Lean\.Meta\.Grind\.Arith\.Cutsat/Egrind.Grind.Arith.Cutsat/g;
   s/Lean\.Meta\.Grind\.Arith/Egrind.Grind.Arith/g;
   s/\bGrindM\b/GoalM/g;
   s/lean_grind_cutsat_/egrind_cutsat_/g;
   s/lean_cutsat_/egrind_cutsat_/g;
   s/\bupdateOccsForElimEq\b/updateOccsForElimEqC/g;
   s/\bdenoteExprUsingCurrVars\b/denoteExprUsingCurrVarsC/g;
   s/\bcheckNoElimVars\b/checkNoElimVarsC/g;
   s/\bfindVarToSubst\b/findVarToSubstC/g;
   s/\bpickVarToElim\?/pickVarToElimC?/g;
   s/\bnormCommRing\?/normCommRingC?/g;
   s/\bcheckCnstrOf\b/checkCnstrOfC/g;
   s/\bcheckCoeffs\b/checkCoeffsCC/g;
   s/\bsatisfiedLe\b/satisfiedLeC/g;
   s/\bisNonlinear\b/isNonlinearC/g;
   s/\bupdateOccs\b/updateOccsC/g;
   s/\bcheckOccs\b/checkOccsC/g;
   s/\bisNegEq\b/isNegEqC/g;
   s/denoteExpr\x27/denoteExprPrimeC/g;
   s/\.getGeneration\b/.getGenerationC/g;
   s/Grind\.getGenerationC\b/Grind.getGeneration/g;
   s/\.eval\?/.evalC?/g;
   s/\bisSorted\b/isSortedCC/g;
   s/\bisZero\b/isZeroCC/g;
   s/\.pp\b/.ppC/g;
 '
