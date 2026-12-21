#!/bin/sh
# Deterministic computations and plot checks for the manuscript.
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/observed" "$tmp/deadline"; rmdir "$tmp"' EXIT
check_form() {
    diff -u "$1" "$tmp/observed"
    printf 'PASS  %s\n' "$2"
}
case "${1:-}" in
  "")
    for name in Dispatch Adaptive Depth Quantum Files Panels Omissions Moments Curve Extremes Peak Neighbors Forms TimeSheets Clerk BinaryReceipt Routes Witnesses
    do
      python3.13 -B "$name.py" > "$tmp/observed"
      check_form "${name}Expected.txt" "$name.py"
    done ;;
  --large)
    python3.13 -B BinaryReceipt.py --large > "$tmp/observed"
    check_form BinaryReceiptLargeExpected.txt 'BinaryReceipt.py --large' ;;
  --gmp)
    # CPPFLAGS and LDFLAGS may supply nonstandard include and library directories.
    "${CXX:-c++}" -O3 -std=c++17 ${CPPFLAGS:-} Deadline.cpp ${LDFLAGS:-} -lgmpxx -lgmp -o "$tmp/deadline"
    "$tmp/deadline" > "$tmp/observed"
    check_form DeadlineExpected.txt 'Deadline.cpp' ;;
  *) echo 'Usage: sh verify.sh [--large|--gmp]' >&2; exit 2 ;;
esac
