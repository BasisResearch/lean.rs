#!/bin/zsh
# egrind M4 CI drift check (mitigation for the top vendoring risk in EGRIND_PLAN.md).
#
# The theory solvers under Egrind/Grind/** are *vendored* — transformed copies of grind's private
# source, pinned to a toolchain version. If the toolchain moves and grind's upstream source changes,
# the vendored copies can silently drift out of sync. This script re-hashes the UPSTREAM grind
# sources (shipped with the active toolchain at $(lean --print-prefix)/src/lean/...) and compares
# them to scripts/vendor_manifest.sha256, the hashes captured at vendoring time (v4.29.1).
#
#   scripts/check_vendor_drift.sh            # verify — nonzero exit on any drift (CI gate)
#   scripts/check_vendor_drift.sh --update   # re-hash upstream + rewrite the manifest (after a
#                                            # deliberate re-vendor + re-audit)
#
# On drift: re-run the vendor transforms (scripts/vendor_*.sh, gen*.sh) against the new source,
# re-audit (experiments/VENDORING_AUDIT.md), then --update this manifest and bump lean-toolchain.
set -e
cd "$(dirname "$0")/.."

PFX=$(lake env lean --print-prefix)
GDIR="$PFX/src/lean/Lean/Meta/Tactic/Grind"
MANIFEST="scripts/vendor_manifest.sha256"
VER=$(cat lean-toolchain)
echo "toolchain: $VER   grind src: $GDIR"

if [ ! -d "$GDIR" ]; then
  echo "ERROR: grind source not found under the active toolchain (is the source component installed?)"
  exit 2
fi

if [ "$1" = "--update" ]; then
  {
    echo "# egrind vendored-source drift manifest — sha256 of the UPSTREAM grind sources"
    echo "# (in \$(lean --print-prefix)/src/lean/Lean/Meta/Tactic/Grind) that Egrind/Grind/** was vendored from,"
    echo "# pinned at toolchain $VER. Regenerate + re-audit on a toolchain bump: scripts/check_vendor_drift.sh --update"
    echo "# format: <sha256>  <relpath-under-grind-src>"
    find Egrind/Grind -name "*.lean" | sort | while IFS= read -r f; do
      rel="${f#Egrind/Grind/}"; u="$GDIR/$rel"
      [ -f "$u" ] && echo "$(shasum -a 256 "$u" | awk '{print $1}')  $rel"
    done
  } > "$MANIFEST"
  echo "manifest updated: $(grep -cv '^#' "$MANIFEST") upstream files hashed"
  exit 0
fi

drift=0; checked=0
while IFS= read -r line; do
  case "$line" in ''|\#*) continue ;; esac
  want="${line%%  *}"; rel="${line#*  }"; u="$GDIR/$rel"
  checked=$((checked+1))
  if [ ! -f "$u" ]; then
    echo "  DRIFT (upstream removed): $rel"; drift=$((drift+1)); continue
  fi
  got=$(shasum -a 256 "$u" | awk '{print $1}')
  if [ "$got" != "$want" ]; then
    echo "  DRIFT (upstream changed): $rel"; drift=$((drift+1))
  fi
done < "$MANIFEST"

if [ "$drift" -ne 0 ]; then
  echo "FAIL: $drift/$checked vendored sources drifted from the pinned toolchain."
  echo "  Re-vendor (scripts/vendor_*.sh, gen*.sh) + re-audit (VENDORING_AUDIT.md), then --update."
  exit 1
fi
echo "OK: all $checked vendored sources match the pinned toolchain ($VER)."
