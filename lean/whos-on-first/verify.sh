#!/bin/sh
# Proof build, axiom audit and independent kernel replay in the pinned distribution.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
for file in Referee/*.lean; do
    name=${file##*/}
    grep -Fqx "import Referee.${name%.lean}" Referee.lean || {
        echo "Missing import for $file" >&2
        exit 1
    }
done
lake build Referee
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Highlights.lean
lake env leanchecker --fresh --verbose Referee
printf '%s\n' "Proof build, dependency audit and kernel replay passed."
