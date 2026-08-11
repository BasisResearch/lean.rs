#!/bin/zsh
# egrind linarith vendoring: CommRing transform + Linarith.Poly / CommRing.Poly public-method renames.
# Distinctive camelCase names use \b (also catches bare recursive/where-clause calls); the generic
# ones (isSorted/div/eval?) are dot-qualified only. Longest first for substring safety.
src="$1"
./scripts/vendor_commring.sh "$src" \
 | perl -pe '
   s/\bgcdCoeffsAux\b/gcdCoeffsAuxL/g;
   s/\bgcdCoeffs\b/gcdCoeffsL/g;
   s/\bcheckCnstrOf\b/checkCnstrOfL/g;
   s/\bcheckNoElimVars\b/checkNoElimVarsL/g;
   s/\bcheckCoeffs\b/checkCoeffsL/g;
   s/\bcheckOccs\b/checkOccsL/g;
   s/\bfindVarToSubst\b/findVarToSubstL/g;
   s/\bpickVarToElim\?/pickVarToElimL?/g;
   s/\bupdateOccs\b/updateOccsL/g;
   s/\bsubstVar\b/substVarL/g;
   s/\bdenoteAsIntModuleExpr\b/denoteAsIntModuleExprL/g;
   s/\btoIntModuleExpr\b/toIntModuleExprL/g;
   s/\.isSorted\b/.isSortedL/g;
   s/\.eval\?/.evalL?/g;
   s/\.div\b/.divL/g;
 '
