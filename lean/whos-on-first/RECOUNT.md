# How many questions if every answer is true?

[Project overview](README.md) · [Proof map](COVERAGE.md) · [Selected statements](Highlights.lean)

The journal must handle up to `e` errors. It may ask for a name by position or a position by name and may repeat a question. We measure the maximum number of questions along paths with at most `t` errors, where `0 ≤ t ≤ e`. The editor chooses the tree before learning the actual error count.

## Exact results

[RecountOptimal](Referee/RecountOptimal.lean) gives the main statement `Referee.Staircase.optimal`. For every `k ≥ 2` and `e ≥ 0`, it proves four claims.

1. There exists one tree correct through `e` errors whose depth on each order and each actual budget `t` is at most `B(k,e)+t`.
2. For every such correct tree, every true order and every `t ≤ e`, any valid depth bound for these paths is at least `B(k,e)+t`.
3. A fixed schedule of length `(e+1)k−1` suffices.
4. Every fixed schedule supporting a correct tree has at least that length.

The Lean definition `base k e` is `B(k,e)=(⌊e/2⌋+1)k−1{e even}`. The manuscript's clique notation has its second argument shifted by one. Specifically, `base k e` is the cost of imposing pair sums of at least `e+1`. The lemmas `even`, `odd` and `climb` in [Staircase](Referee/Staircase.lean) give

| Allowed errors | Cost with no actual errors | Increase to next row |
| --- | ---: | ---: |
| `2m` | `(m+1)k−1` | `1` |
| `2m+1` | `(m+1)k` | `k−1` |

[TranslationRecount](Referee/TranslationRecount.lean) proves adaptive cost `e+1+t` and fixed cost `2e+1` for every word length of at least one bit. Each candidate translation gives a distinct answer at any given position. In the adaptive proof a single position is asked until an answer has occurred `e+1` times. In the fixed proof it is asked `2e+1` times.

## Adversarial paths

[Recount](Referee/Recount.lean) works with the same decision trees as the one-error development. `Safe f u T e` requires the output `u` for all answer paths with at most `e` disagreements against the answer function `f`. `Limited f T t n` bounds the number of questions by `n` on all paths using at most `t` errors against `f`. Both descend through each affordable reply and charge a discrepancy at the current question. The two conditions serve different purposes. The depth bound on honest paths does not constrain what the editor may do after seeing a contradiction.

The key lemma `delayed_distance` starts with a correct tree and a putative depth bound `n` for one true order. Follow that order for up to `n−t` slots. Every different possible byline must already disagree in more than `e` places. Otherwise follow the second byline for the last `t` slots. The first explanation then uses at most `t` errors, while the second stays within its tolerance, and both demand different leaf labels. The proof includes early stopping. For a fixed schedule the earlier lemma `Questions.fixed_separation` instead requires more than `2e` differing replies.

To test a transposition in an arbitrary order `p`, `exchange_dist` relabels a reverse question about a name by its true position in `p`. In either direction a swap of positions `i,j` changes precisely those replies charged to either position. The count constraint for a clique is a lower bound on each pair sum. `clique` proves its exact arithmetic lower bound by separating a position with count below the rounded half when there is one. The remaining positions must offset its deficit. `adaptive_lower` and `fixed_lower` apply it to the full population.

## Paying only for true replies

The upper bound uses a different account of the same trees. `Good f u T e c` promises a correct output, an error allowance of `e` and a limit of `c` **truthful** replies. `guarantees` turns this into `Safe` plus `Limited` at `c+t` for every `t ≤ e`. This is where a single adaptive policy is made to work for all actual budgets.

[Batch](Referee/Batch.lean) proves a threshold policy as a decision-tree existence result. In one batch, repeat a question until one answer occurs `a` times. An impossible history can terminate as soon as all candidates exceed their error budgets. A fuel bound ensures the tree is finite. For a possible answer `x`, let `r(x)` and `m(x)` count agreements and disagreements in this batch. Then

* `r(x) ≤ a` for every answer, with equality for the winner.
* For distinct answers `x,y`, every occurrence of `x` disagrees with `y`, so `r(x) ≤ m(y)`.

For a candidate predicting `x`, add `m(x)` to its error count and save `a−r(x)` truthful replies. If another candidate predicts `y ≠ x`, the first candidate's saving plus the second's errors is at least `a`. [Thresholds](Referee/Thresholds.lean) sums both inequalities over the distinct initial questions. The resulting theorem `threshold_tree` needs two facts. Different outputs must disagree on thresholds summing to more than `e`. For any recorded winners, at most two different outputs can lie within weighted discrepancy `e` of them.

With two survivors, `runoff` asks a distinguishing question. Every answer decreases at least one candidate's remaining error allowance. Every truthful answer for one candidate consumes one unit of the other candidate's allowance. If `C` is the first candidate's unused truthful budget and `L` is the other one's error count, the strict inequality `C+L>e` pays for the comparison until only one candidate survives.

## The permutation schedules

For `e=2m+1`, every position receives threshold `m+1`. For `e=2m`, one position receives threshold `m` and the others receive `m+1`. This includes a zero threshold when `e=0`. No reply is consumed at that position. Every two thresholds sum to at least `e+1`.

[CloseOrders](Referee/CloseOrders.lean) proves that two permutations with distinct outputs disagree in at least two positions. A candidate within the weighted error budget therefore misses at most one recorded winner. `two_repairs` proves at most two possible bylines. If a permutation differs from the winners at one position, another position truthfully records the same name. Any repair must alter one of these two entries. Two permutations changing the same entry agree everywhere.

For the fixed schedule, `copies` expands each query to its assigned number of occurrences. `copies_distance` proves equality between ordinary discrepancy on this expanded list and weighted discrepancy on the original positions. Choosing the same threshold rule at tolerance `2e` gives one position with `e` copies and all others with `e+1` copies. `fixed_decode` constructs a correct decision tree from pairwise separation.

## Other menus

Write `q` for a noiseless question budget and `d=min(2q,k)`.

* [Cliques](Referee/Cliques.lean) proves `clique_adaptive` and `clique_fixed` for any disjoint family of cliques of size at least two. A clique requires the menu to contain all the indicated single transpositions relative to the specified order. Other outcomes are unrestricted. The adaptive lower bound uses a nonempty family. For `d` covered positions in `d−q` cliques, `bill_even` and `bill_odd` give `md+q+t` when `e=2m` and `(m+1)d+t` when `e=2m+1`. For fixed schedules the same calculation gives `ed+q`.
* [RepeatPolicy](Referee/RepeatPolicy.lean) proves cost `(e+1)q+t` from any noiseless adaptive decision tree, including trees using reverse queries. Given a noiseless fixed list, `fixed_menu` attains `ed+q` by choosing between two schedules. One repeats every listed question `2e+1` times. The other asks every position `e` times and appends the determining list.
* [Shortlist](Referee/Shortlist.lean) gives high thresholds `m+1` to a fixed determining set of positions and threshold `m` to all other positions for `e=2m`. At most one order matches every high answer. Any order missing a high answer can miss only that entry. `if_matching` excludes two different such repairs in the presence of an order matching all high entries.
* [MenuPrice](Referee/MenuPrice.lean) combines these policies. `direct_upper` assumes a fixed determining set of `q` distinct positions. `direct_lower` assumes the stated disjoint-clique certificate. When both certificates apply with the same `q` these formulas match.

## Scope

The tree witnesses in these repeated-question results use classical choice. They prove existence and query counts. They give no running-time or memory bound for finding the surviving orders. The one-error decoders in [Correction](Referee/Correction.lean) and [Appointment](Referee/Appointment.lean) remain executable.

The proofs concern the sets of possible bylines supplied to the editor. They do not construct the journals or their public data. The intermediate-menu proofs do not derive a fixed determining set of positions from a general adaptive decision tree. The manuscript's sharper adaptive policy with high questions chosen online in either direction and its constructions of the extremal menus for each `q` remain separate arguments.
