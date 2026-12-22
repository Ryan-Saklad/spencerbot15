# Who’s on First? in Lean

[Manuscript](../../preprints/whos-on-first/whos-on-first.pdf) · [Proof map](COVERAGE.md) · [Statements](Highlights.lean)

The two-person rule divides three points by averaging the marginal contributions in each order of arrival. [Desk](Referee/Desk.lean) checks the scores and the two causal models. [Race](Referee/Race.lean) verifies the ordered search, including permanence of either decision. [Diagonal](Referee/Diagonal.lean), [Bridge](Referee/Bridge.lean) and [Arithmetic](Referee/Arithmetic.lean) construct the target, prove the connection to the desk and derive the result from explicit syntax, proof and consistency hypotheses.

[Order](Referee/Order.lean) separately proves the optimal number of bits, the monotone score construction and eventual stabilization from discovery of positive bits. The iteration over signed extensions and instantiation for ZFC are written arguments. No proof of consistency is supplied.

From this directory, run `sh verify.sh` with the [pinned Lean toolchain](lean-toolchain). The script builds the project, audits axiom dependencies, checks the selected statements in [Highlights.lean](Highlights.lean) and replays the compiled proofs with `leanchecker --fresh`.

[Credit](Referee/Credit.lean) proves the sharp maximum score and total increment bounds, with simultaneous optima for two through four names. [Selector](Referee/Selector.lean) treats finite menus of games, including exact extensions conditional on proof rules and consistency. The enumeration, central denominator construction, convex dispersion bounds and bit costs of a public counter rely on the written arguments and the accompanying finite checks.

## Review and correspondence

[Correspondence](Referee/Correspondence.lean) proves the first report gives the losing name and that a later opposing proof must exist under the scanner and trace assumptions. [ReplyAll](Referee/ReplyAll.lean) proves the delivery-time lower bound and necessary equality conditions on lists of marked times. [Receipts](Referee/Receipts.lean) proves that no adaptive sequence of joint acknowledgements can order two different names. It also checks the five-round example.

See the [hypotheses and limits](COVERAGE.md#review-and-correspondence). The projective geometry, proof selector for ZFC, and minimax and coding arguments are in the manuscript.

## Who came 713th?

[Balance](Referee/Balance.lean), [Pairs](Referee/Pairs.lean) and [Blocks](Referee/Blocks.lean) prove the structural lower bound of `4b−2` outstanding rulings for the independent-switch desk under explicit score, parity and weight hypotheses. For ten switches this gives 38. The proof of block symmetry recovers the imbalance of each step from the paired score counts, in order of increasing magnitude.

[Byline](Referee/Byline.lean) proves the score identity for one pair and the remaining quartets, and derives the full byline from any one name and position. In particular, if author 15 is 713th, author 711 is first. The construction assumes the prescribed groups and initial shares are available. The [proof map](COVERAGE.md) separates the algebra from those realization hypotheses.

## One incorrect confirmation

The editor can ask for the name at a position or the position of a name. Any one reply may be false. [Majority](Referee/Majority.lean) proves that three distinct positions suffice at the XOR desk and two questions cannot suffice. With all permutations possible, [Correction](Referee/Correction.lean) asks the duplicated name for its position only when needed. [Appointment](Referee/Appointment.lean) proves that the optimal worst-case budgets for `k ≥ 2` are `k+1` adaptive questions and `2k−1` prefiled questions. For 1,024 names these are 1,025 and 2,047.

The three algorithms never repeat a question. At the permutation desk two false answers defeat every protocol under that restriction, even with adaptive questioning and no numerical depth bound. [QuestionRuns](Referee/QuestionRuns.lean) includes executable four-name examples and the correctness theorem for the transcript interpreter. The [proof map](COVERAGE.md) describes the model and the tie between these claims and the byline constructions.

## Repeated questions and the cost of an erratum

[Recount proofs](RECOUNT.md) cover any allowed error count `e` and any actual count up to `t ≤ e`. One adaptive strategy works for every `t`. The lower bound applies separately to each true byline, even if all its replies turn out to be truthful.

| Desk | Adaptive questions | Fixed questions |
| --- | ---: | ---: |
| All permutations, `k ≥ 2` | `k(⌊e/2⌋+1) − 1{e even} + t` | `(e+1)k−1` |
| XOR translations on at least one bit | `e+1+t` | `2e+1` |

For 1,024 authors the honest adaptive cost at the permutation desk starts at 1,023, 1,024, 2,047, 2,048 and 3,071 as the error allowance grows from zero through four. [Staircase](Referee/Staircase.lean) proves the alternating increments for every population size. [RecountOptimal](Referee/RecountOptimal.lean) proves the full permutation optimum. [TranslationRecount](Referee/TranslationRecount.lean) proves the translation case.

These are existence proofs for decision trees with mathematical access to the possible orders. The proof of the general menu bound has additional scope conditions listed in [RECOUNT.md](RECOUNT.md).

## A request to restore the typographical error

The editor asks each of the 1,024 positions and each of the 1,024 names exactly once. [Typo](Referee/Typo.lean) proves the counts for any initial order and any single incorrect reply. [Corrections](Referee/Corrections.lean) identifies the actual sets of orders added or removed by fixing it.

| Allowed errors | Before correction | After correction | Change |
| ---: | ---: | ---: | ---: |
| 4 | 1,024 | 523,777 | 522,753 restored |
| 5 | 524,799 | 523,777 | 1,022 removed |

The short list at four errors still permits **every answer to the affected question**. Every other question in that direction has exactly two possible answers. [LocalAmbiguity](Referee/LocalAmbiguity.lean) proves this for any team size admitting a typo.

[Counting proofs](AMBIGUITY.md) covers the general formulas, the comparison with two individually consistent but conflicting lists, and the limits of the verification. The count proofs use finite permutations and support sizes throughout.

## The registrar checks the byline

The editor receives two completed forms, each a permutation. The registrar can verify either the name in a position or the position of a name. [AnyBudget](Referee/AnyBudget.lean) gives the largest number of replies that can still be correct after **any** record of truthful inspections.

With 1,024 names the journal is assured that at least three of the 2,048 replies are correct. [Registrar](Referee/Registrar.lean) proves that every adaptive inspection tree of depth at most 510 leaves a completion supporting this assurance. [CertifiedAudit](Referee/CertifiedAudit.lean) constructs a pair of forms and a true byline for which 511 inspections disprove it, all 2,048 replies are false and the forms disagree on one cycle of length 511.

This establishes the minimum certificate size in the example. Finding such a certificate without already knowing the true order poses a different question. See the [proof map](COVERAGE.md) for the exact scope.
