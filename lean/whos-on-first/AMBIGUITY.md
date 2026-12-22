# Counting possible bylines from a complete record

[Proof map](COVERAGE.md) · [Selected Lean statements](Highlights.lean) · [Manuscript](../../preprints/whos-on-first/whos-on-first.pdf)

The desk accepts every permutation of `k` names as a possible underlying order. Each position identifies an author, and each author identifies a position. A candidate survives if at most `e` of these `2k` answers would have to be false. All new declarations are in `Referee.Ambiguity`.

## What the figure counts

In [Typo](Referee/Typo.lean), `four_five` proves the following formulas for every population admitting a wrong reply, with arbitrary original order and either direction of the mistake. Write `C(k,r)` for a binomial coefficient.

| Record | Four allowed errors | Five allowed errors |
| --- | ---: | ---: |
| Consistent | `1+C(k,2)` | `1+C(k,2)` |
| One typo | `k` | `1+C(k,2)+(k−2)` |

`journal` specializes these results to 1,024 names. More strongly, `changed_lists` in [Corrections](Referee/Corrections.lean) counts the set differences. At four errors fixing the typo restores 522,753 orders without removing any. At five errors it removes 1,022 orders without restoring any.

A shorter list can still conceal the one entry a reader cares about. [LocalAmbiguity](Referee/LocalAmbiguity.lean) proves that at four errors the list for a damaged record is exactly the original order together with all transpositions involving the affected index. Consequently, if one author mistyped their position, that author may still occupy every position. Each other author may occupy their confirmed position or the affected author's original position. The analogous statement holds when the wrong answer was a name supplied for a position. `possible_reply` gives both directions of this characterization. For a unanimous record `eligible` gives every name at every position.

## Distances and labels

[FullRecord](Referee/FullRecord.lean) uses the permutation desk's `Order k`, consisting of a name-at-position map and its two-sided inverse. The complete list of queries is proved duplicate-free and exhaustive, with length `2k`. `Candidate` evaluates the number of discrepancies by traversing those questions using `Questions.dist`.

For the direction under study, let `x` be the question that was answered incorrectly. The replacement is the original answer at another index `y`. Since those replies form a permutation, `all_typos` shows this covers every possible single false reply. If the clerk transcribed a position incorrectly, both `x` and `y` are author indices.

A relative permutation `s` records which original answer each candidate uses at each index. `relative_injective` and `relative_onto` show that this relabelling preserves distinct candidates and misses none. `score` proves that a candidate moving `m` indices relative to the original differs in exactly `2m` replies across the two directions. The inverse direction contributes the same number after reindexing. `typo_score` replaces the discrepancy at just one query. Equivalently,

`damaged errors + 1{s(x) ≠ x} = 2m + 1{s(x) ≠ y}.`

## Why the counts are exact

[ExactList](Referee/ExactList.lean) defines `Exact P n` by a witness list of length `n` with no repetitions and membership equivalent to `P`. It proves uniqueness of that length and rules for disjoint union, bijective images and equal-sized partitions. A count of valid permutations therefore certifies the entire candidate set. The formal objects are finite lists, including when their length is too large to compute by direct enumeration.

`D(r)`, represented by `derange r`, counts permutations on `r` indices having no fixed points. The definition filters the finite ranking enumeration from [Order](Referee/Order.lean). `short_counts` checks `D(0),…,D(3)=1,0,1,2` by kernel reduction. These are the only derangement numbers needed numerically for the figure.

[Derangements](Referee/Derangements.lean) lifts a permutation on the indices of a duplicate-free list to a permutation fixing the complement of that list. Restricting an ambient permutation that moves precisely the listed indices gives the inverse. Thus a specified set of `m` moved indices contributes `D(m)` orders. With a specified source in this set, all other members are equally frequent destinations. `fixed_destination` proves this by conjugating with a swap of destinations, then partitioning the actual list. Requiring one particular new destination contributes `D(m)/(m−1)` when `m ≥ 2`.

[SupportCounts](Referee/SupportCounts.lean) counts the choices of moved indices by Pascal recursion. `count_shapes` maintains a mandatory list and a disjoint optional list. Each optional index is either added to the mandatory list or left fixed. This also proves the counts vanish if the requested number of additional indices exceeds the available population.

[Shells](Referee/Shells.lean) uses the recursion to obtain three counts.

| Condition | Count |
| --- | ---: |
| Exactly `m` indices move | `C(k,m) D(m)` |
| Exactly `m≥1` move, including `x` | `C(k−1,m−1) D(m)` |
| Exactly `m≥2` move and `s(x)=y` for prescribed distinct indices | `C(k−2,m−2) D(m)/(m−1)` |

In the last row the formal proof divides the derangement count before multiplying. The partition proves exact divisibility.

## General cost of a correction

Write `H(r)` for the sum of the first row of the table over `0 ≤ m ≤ r`. The unanimous record admits `H(⌊e/2⌋)` orders by `clean_list`. The changed discrepancy equation yields the exact boundary cases.

* **Even allowance** `e=2r`. All orders with `m<r` survive. At `m=r` precisely the orders moving `x` survive. No order with a larger support survives. Fixing the typo adds exactly `C(k−1,r) D(r)` orders, all fixing `x`. See `even_test`, `even_list` and `restored`.
* **Odd allowance** `e=2r+1`. Every order with `m≤r` survives. At `m=r+1` only orders using the new arrow `s(x)=y` survive. For `r≥1` fixing the typo deletes exactly `C(k−2,r−1) D(r+1)/r` such orders. See `odd_test`, `odd_list` and `withdrawn`.

The Lean formulas with positive half-allowance use the predecessor as their parameter to avoid subtraction at the boundary. `zero_list` and `one_list` treat the smallest allowances separately. An actual typo leaves no candidates at zero allowed errors and exactly one candidate at one allowed error.

## Two conflicting directions

[ConflictingRecords](Referee/ConflictingRecords.lean) changes one additional answer in the damaged direction. The index `y` now uses the original answer at `x`. This produces an entire transposition on that side, while the opposite direction continues to report the original order.

At odd allowance `e=2r+1` with `r≥1`, `odd_comparison` counts both differences between the new list and the one-typo list.

* The new record loses the orders moving exactly `r` indices and fixing both `x` and `y`. Their count is `C(k−2,r) D(r)`.
* It gains the orders moving `r+1` indices with `s(y)=x` and `s(x)≠y`. Swapping the two inputs contracts these orders to ones moving `r` indices, fixing `x` and moving `y`. The swap is its own inverse. Their count is `C(k−2,r−1) D(r)`.

`conflict_list` gives the entire new count. [Transition](Referee/Transition.lean) proves the strict comparison for `2 ≤ r ≤ k−1`. The one-typo list is longer if `e<k`, the two lists tie if `e=k`, and the two-direction conflict gives the longer list if `e>k`. The proof includes the adjacent-binomial identity and positivity of the relevant derangements via a cyclic permutation. For 1,024 authors and five allowed errors, `illustrated_conflict` gives 4,090 orders for the conflict, compared with 524,799 for the typo.

These pairwise comparisons do not settle which record is most ambiguous among all possible response tables. The manuscript's global record bounds and their finite calculations have separate scope.
