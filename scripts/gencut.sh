#!/bin/zsh
src="$1"; note="$2"
echo "/-"
echo "Vendored from Lean toolchain v4.29.1: ${src#*/src/lean/}"
echo "Copyright (c) 2025 Amazon.com, Inc. All Rights Reserved. Apache 2.0. Authors: Leonardo de Moura."
echo "egrind M3 vendoring (cutsat). $note"
echo "-/"
./scripts/vendor_cutsat.sh "$src" \
  | awk '/^builtin_grind_propagator/{skip=1; next} skip && /^[^[:space:]]/{skip=0} !skip{print}' \
  | awk 'BEGIN{skip=1} skip && /^-\/$/ {skip=0; next} !skip {print}' \
  | perl -pe 's{^import Egrind\.Grind\.Arith\.CommRing\.(Poly|ToExpr|VarRename)$}{import Lean.Meta.Tactic.Grind.Arith.CommRing.$1}' \
  | perl -pe 's{^import Egrind\.Grind\.Arith\.Cutsat\.(ToExpr|VarRename)$}{import Lean.Meta.Tactic.Grind.Arith.Cutsat.$1}' \
  | grep -vE "^import Lean.Meta.Tactic.Grind.(Types|Simp|Diseq|ProofUtil|Split)$" \
  | perl -pe 's{^import Lean\.Meta\.Tactic\.Grind\.OrderInsts$}{import Egrind.Grind.OrderInsts}' \
  | awk '/^namespace Egrind/ && !ins {print "open Lean Meta"; print "open Lean.Meta.Sym (isSameExpr ExprPtr)"; ins=1} {print}'
