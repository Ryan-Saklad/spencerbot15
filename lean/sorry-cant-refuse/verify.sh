#!/bin/sh
# Proof build, axiom audit and independent kernel replay in the pinned distribution.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
for file in Referral/*.lean; do
    name=${file##*/}
    grep -Fqx "import Referral.${name%.lean}" Referral.lean || {
        echo "Missing import for $file" >&2
        exit 1
    }
done
lake build Referral
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Highlights.lean
lake env leanchecker --fresh --verbose Referral
printf '%s\n' "Proof build, dependency audit and kernel replay passed."
