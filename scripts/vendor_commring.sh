#!/bin/zsh
src="$1"
awk '!/^module$/ && !/^prelude$/ && !/^public section$/' "$src" \
 | grep -v -E '^[[:space:]]*trace(_goal)?\[' \
 | perl -pe '
   s/^public import /import /;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.CommRing/Egrind.Grind.Arith.CommRing/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.Linear/Egrind.Grind.Arith.Linear/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.Util/Egrind.Grind.Arith.Util/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.EvalNum/Egrind.Grind.Arith.EvalNum/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.Insts/Egrind.Grind.Arith.Insts/g;
   s/Lean\.Meta\.Grind\.Arith\.CommRing/Egrind.Grind.Arith.CommRing/g;
   s/Lean\.Meta\.Grind\.Arith/Egrind.Grind.Arith/g;
   s/\.mulM\b/.mulRM/g;  s/\.mulConstM\b/.mulConstRM/g;  s/\.mulMonM\b/.mulMonRM/g;
   s/\.combineM\b/.combineRM/g;  s/\.spolM\b/.spolRM/g;
   s/\.findSimp\?/.findSimpR?/g;  s/\.findInvNumeralVar\?/.findInvNumeralVarR?/g;
   s/\.toPolyM\?/.toPolyRM?/g;  s/\bdenoteAsRingExpr\b/denoteAsRingExprE/g;  s/denoteExpr/denoteE/g;
   s/\bGrindM\b/GoalM/g;
 '
