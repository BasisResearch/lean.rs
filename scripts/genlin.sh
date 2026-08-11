#!/bin/zsh
# Generate a vendored egrind linarith file: header + transformed body + import/open fixups.
# $1 = grind src path, $2 = one-line note
src="$1"; note="$2"
echo "/-"
echo "Vendored from Lean toolchain v4.29.1: ${src#*/src/lean/}"
echo "Copyright (c) 2025 Amazon.com, Inc. All Rights Reserved. Apache 2.0. Authors: Leonardo de Moura."
echo "egrind M3 vendoring (linarith). $note"
echo "-/"
./scripts/vendor_linear.sh "$src" \
  | awk 'BEGIN{skip=1} skip && /^-\/$/ {skip=0; next} !skip {print}' \
  | perl -pe 's{^import Egrind\.Grind\.Arith\.CommRing\.(Poly|ToExpr|VarRename)$}{import Lean.Meta.Tactic.Grind.Arith.CommRing.$1}' \
  | perl -pe 's{^import Egrind\.Grind\.Arith\.Linear\.(ToExpr|VarRename)$}{import Lean.Meta.Tactic.Grind.Arith.Linear.$1}' \
  | perl -pe 's{^import Lean\.Meta\.Tactic\.Grind\.OrderInsts$}{import Egrind.Grind.OrderInsts}' \
  | grep -vE "^import Lean.Meta.Tactic.Grind.Arith.Cutsat" \
  | perl -pe 's/canonExpr e := do shareCommon \(← canon e\)/canonExpr e := return e/; s/synthInstance\? e := Grind\.synthInstance\? e/synthInstance? e := liftM (Lean.Meta.synthInstance? e)/' \
  | grep -vE "^import Lean.Meta.Tactic.Grind.(Types|Simp|Diseq|ProofUtil)$" \
  | awk '/^namespace Egrind/ && !ins {print "open Lean Meta"; print "open Lean.Meta.Sym (isSameExpr ExprPtr)"; ins=1} {print}'
