#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
tmp=$(mktemp -d)
trap 'rm -f "$tmp/observed" "$tmp/data"; rmdir "$tmp"' EXIT
run_check() {
  python3.13 "$1" > "$tmp/observed"
  diff -u "$2" "$tmp/observed"
  printf 'PASS  %s\n' "$1"
}
run_check DeskChecks.py DeskExpected.txt
run_check Middle.py MiddleExpected.txt
run_check ScoreChecks.py ScoreExpected.txt
run_check OnePaperChecks.py OnePaperExpected.txt
run_check LayerChecks.py LayerExpected.txt
run_check RoundingChecks.py RoundingExpected.txt
run_check FiveAudit.py FiveExpected.txt
run_check Outstanding.py OutstandingExpected.txt
run_check Council.py CouncilExpected.txt
run_check AllOrders.py AllOrdersExpected.txt
run_check PriceChecks.py PriceExpected.txt
run_check Compact.py CompactExpected.txt
run_check RecountChecks.py RecountExpected.txt
run_check Balance.py BalanceExpected.txt
run_check MailingChecks.py MailingExpected.txt
run_check Consensus.py ConsensusExpected.txt
run_check LastReplies.py LastRepliesExpected.txt
run_check Residues.py ResiduesExpected.txt
run_check OnePoint.py OnePointExpected.txt
run_check Refutation.py RefutationExpected.txt
run_check Amplification.py AmplificationExpected.txt
run_check Batches.py BatchesExpected.txt
run_check Priority.py PriorityExpected.txt
run_check HalfPrice.py HalfPriceExpected.txt
run_check ReplyAll.py ReplyAllExpected.txt
