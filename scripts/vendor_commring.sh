#!/bin/zsh
# egrind CommRing/Linear vendoring transform: drop module keywords; replace trace/trace_goal lines
# with `pure ()` (preserves branch bodies); retarget namespaces + vendored import paths; rename the
# clashing public helper methods; GrindM -> the shim's GoalM.
src="$1"
awk '!/^module$/ && !/^prelude$/ && !/^public section$/' "$src" \
 | perl -pe 's/^(\s*)trace(_goal)?\[[^\]]*\].*$/${1}pure ()/' \
 | perl -pe '
   s/^public import /import /;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.CommRing/Egrind.Grind.Arith.CommRing/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.Linear/Egrind.Grind.Arith.Linear/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.Cutsat/Egrind.Grind.Arith.Cutsat/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.Util/Egrind.Grind.Arith.Util/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.EvalNum/Egrind.Grind.Arith.EvalNum/g;
   s/Lean\.Meta\.Tactic\.Grind\.Arith\.Insts/Egrind.Grind.Arith.Insts/g;
   s/Lean\.Meta\.Grind\.Arith\.CommRing/Egrind.Grind.Arith.CommRing/g;
   s/Lean\.Meta\.Grind\.Arith\.Linear/Egrind.Grind.Arith.Linear/g;
   s/Lean\.Meta\.Grind\.Arith/Egrind.Grind.Arith/g;
   s/\.mulM\b/.mulRM/g;  s/\.mulConstM\b/.mulConstRM/g;  s/\.mulMonM\b/.mulMonRM/g;
   s/\.combineM\b/.combineRM/g;  s/\.spolM\b/.spolRM/g;
   s/\.findSimp\?/.findSimpR?/g;  s/\.findInvNumeralVar\?/.findInvNumeralVarR?/g;
   s/\.toPolyM\?/.toPolyRM?/g;  s/\bdenoteAsRingExpr\b/denoteAsRingExprE/g;  s/denoteExpr/denoteE/g;
   s/\bGrindM\b/GoalM/g;
 '
