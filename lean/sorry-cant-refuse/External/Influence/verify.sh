#!/bin/sh
# Check Turturean's determinant implication and the mean-cost application.
# Read committed files only. The external workspaces are never edited.
set -eu
if [ "$#" -ne 2 ]; then
  printf '%s\n' 'Usage: sh External/Influence/verify.sh /path/to/aaronson-ambainis /path/to/built-Mathlib-project' >&2
  exit 2
fi
repo=$(cd "$1" && pwd -P)
project=$(cd "$2" && pwd -P)
cd "$(dirname "$0")/../.."
root=$(pwd -P)
src=$root/External/Influence
pin=2a6ceaef872ae993708950f951989134084b851a
mathpin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
base=$root/.lake/influence
mkdir -p "$base"
export LEAN_NUM_THREADS=2
if [ -d "$project/.lake/packages/mathlib/Mathlib" ]; then
  ml=$project/.lake/packages/mathlib
else
  ml=$project
fi
if [ "$(git -C "$ml" rev-parse HEAD)" != "$mathpin" ] ||
   [ ! -f "$ml/.lake/build/lib/lean/Mathlib.olean" ]; then
  echo "Expected a project with built Mathlib $mathpin (v4.36.0)" >&2
  exit 2
fi
git -C "$repo" cat-file -e "$pin^{commit}"
git -C "$ml" diff --exit-code HEAD -- Mathlib Mathlib.lean
test "$(cat "$project/lean-toolchain")" = "$(cat lean-toolchain)"
# Keep imported code and its warnings separate from the local strict build.
out=$base/lib
copy=$base/src
mkdir -p "$out/External/Influence"
paths=$(cd "$project" && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$paths"
: > "$base/upstream.log"
while read -r name; do
  key=AaronsonAmbainis/$name
  mkdir -p "$copy/$(dirname "$key")" "$out/$(dirname "$key")"
  git -C "$repo" show "$pin:$key.lean" > "$base/input.lean"
  # Lean 4.33.0 / Mathlib v4.33.0 used a curried coeff m p. Five lines
  # across DetLow/Unit and DetBij/Perm need the v4.36.0 notation p.coeff m.
  case "$name" in
  DetLow/Unit)
    sed -e 's/coeff m (u \* q) = coeff m q/(u * q).coeff m = q.coeff m/' \
        -e 's/coeff 0 u/u.coeff 0/' -e 's/coeff b q/q.coeff b/' \
        -e "s/coeff m' q/q.coeff m'/" "$base/input.lean" > "$copy/$key.lean" ;;
  DetBij/Perm)
    sed -e 's/coeff m (u • p)/(u • p).coeff m/' -e 's/coeff m p/p.coeff m/' \
        "$base/input.lean" > "$copy/$key.lean" ;;
  *) cp "$base/input.lean" "$copy/$key.lean" ;;
  esac
  echo "Checking $key"
  lean -j2 -M6000 -R "$copy" -o "$out/$key.olean" "$copy/$key.lean" \
    >> "$base/upstream.log" 2>&1 || { tail -35 "$base/upstream.log" >&2; exit 1; }
done < "$src/modules"

for m in Layers Faces Pairs Bracket Oracles Forward Rows Stopping Audit; do
  key=External/Influence/$m
  echo "Checking $key"
  lean -j2 -M6000 -DwarningAsError=true -R "$root" -o "$out/$key.olean" "$root/$key.lean" \
    > "$base/$m.log" 2>&1 || { cat "$base/$m.log" >&2; exit 1; }
done
diff -u "$src/Expected.txt" "$base/Audit.log"
cat "$base/Audit.log"
leanchecker --verbose --fresh External.Influence.Audit
printf '%s\n' 'Imported determinant result and local influence argument replayed.'
