#!/bin/sh
# The optional dependency is provided as a path. This script does not clone it.
set -eu
if [ "$#" != 1 ]; then echo "Usage: sh External/verify.sh /path/to/OpenTuring" >&2; exit 2; fi
upstream=$(cd "$1" && pwd -P)
cd "$(dirname "$0")/.."
here=$(pwd -P)
pin=a7c69d95ed063587a2d5d934a70c5a40b7faa0a6
if [ "$(git -C "$upstream" rev-parse HEAD)" != "$pin" ]; then
    echo "This check targets OpenTuring $pin" >&2
    exit 2
fi
git -C "$upstream" diff --exit-code HEAD -- ZF155 OpenTuring Vendor
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
lake build Referral.Clock
out="$here/.lake/build/lib/lean"
mkdir -p "$out/External"
cd "$upstream/ZF155/formalization"
python3.13 -B ../scripts/generate.py
lake build Solution ZF155.Supplement.Schedule ZF155.Supplement.Obstruction
lake env lean -j1 -M4096 Audit.lean > "$here/.lake/zf-axioms.txt"
diff -u ../docs/axioms.txt "$here/.lake/zf-axioms.txt"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -DwarningAsError=true -R "$here" -o "$out/External/ZFReceipt.olean" \
    "$here/External/ZFReceipt.lean" > "$here/.lake/zf-receipt.txt"
diff -u "$here/External/Expected.txt" "$here/.lake/zf-receipt.txt"
cat "$here/.lake/zf-receipt.txt"
lake env leanchecker --fresh --verbose External.ZFReceipt
printf '%s\n' "ZF receipt and imported declarations replayed."
