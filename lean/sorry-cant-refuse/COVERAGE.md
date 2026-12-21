# Proof map

[Manuscript](../../preprints/sorry-cant-refuse/sorry-cant-refuse.pdf) · [Build instructions](README.md) · [Check the statements](Highlights.lean)

All names in the first two sections have prefix `Referral.`. Sections refer to the manuscript. Each entry specifies the portion proved.

## Core results

| Paper | Declaration and interpretation |
|---|---|
| Section 2. The contribution of the refusal | [Dispatch](Referral/Dispatch.lean) proves equality on common tapes (`old_or_new`), necessary contributions of refusal and fallback on a successful tape (`cause`), the distinction between an individual and a program intervention (`pivotal`, `sole`), and the first 99% threshold of 35 projects (`threshold`). `necessity` gives the full rational interval for one cell of a coupling. [Clock](Referral/Clock.lean) checks the grade and pair counts. |
| Section 3. Permission to refuse | [Gate](Referral/Gate.lean) specifies a recursive rational lottery on the unfinished parity. `sharp` proves an upper bound and produces an attaining strategy for every positive length and all nonnegative rational tolerances and query budgets. `must_answer` covers a gate that never finishes reading the file. `Projection` records the two refusal masses that a panel can distinguish. The translation to the original utility experiment is in the text. |
| Section 3.4. The last question | [Permission](Referral/Permission.lean) starts with rational signed changes on the cube. It proves the ceiling characterization, parity restriction, early-refusal bound, attainment at exact agreement and the need to read all bits on any permissible refusal. See below for the model and limits. |
| Section 3. One exception | [Cube](Referral/Cube.lean) proves the width bound from the edge sums, the bound with one designated exemption on each fibre (`exception`), and a construction for an exempt point (`attain`). Its sums are unnormalized. |
| Section 5. Two desks | [Partition](Referral/Partition.lean) constructs a partition of a list with a directed error count. The coefficient in `stability` is one third. [TwoDesks](Referral/TwoDesks.lean) proves the failure and gain bounds given a width witness and supplies a coloring criterion. List repetitions implement rational weights. The geometric bound on width for the given quotas and the sampling rate in Section 6 are separate arguments. |
| Section 7. Incomplete panels | [Panels](Referral/Panels.lean) proves the exact parity optimum, the equality case and an overlap bound for approximate agreement. [Tight](Referral/Tight.lean) handles unequal tolerances for every number of ordinary questions at least two. The three audit classes are detailed below. |
| Section 12. One step on average | [Clock](Referral/Clock.lean) uses an arbitrary sequence of terminal flags. `lift_iff` proves equivalence between a better count at some finite cutoff and a true flag at some time. `gap` computes the finite tally after a first halt. `uniformMeter` quantifies over a family of controllers. The optional [ZF result](External/ZFReceipt.lean) supplies a particular machine. |
| Appendix A. Interruptions | [Relays](Referral/Relays.lean) uses sets of live relays and an increasing verdict. For any downward-closed family of checks, `characterize` gives necessary and sufficient conditions on the ordered switch relation. `extremes` realizes the largest and smallest relations on the same supports. The interpretation in actual causation, design counts and follow-up costs are separate. |
| Appendix B. A randomized audit of two identical files | [Seeds](Referral/Seeds.lean) proves the adaptive error inequality for finite trees from restriction-level count, exception and coverage hypotheses. The family, the logical inputs and the formal results are described below. |

## The last question

Given a rational signed table, `Permission.ceiling` checks the equivalence between zero cost and the full family of rational eligibility tests. Under the strict gap in Theorem 6, `safe_iff` locates all permissible refusals. `GateTree` allows adaptive bit queries, rational random choices and stopping with either response. `Run` records only possible branches. `refusal_reads_all` applies to every possible refusal and `optimum_reads_all` to every run of a rate maximizer with strictly positive record weights.

`early_balance` pairs unfinished records by parity. In `early_bound` the sum over inputs is unnormalized, so division by two gives the coefficient in equation (10) after writing the sum as 2ᵐ times the uniform mean. `early_sharp` realizes equality at zero panel discrepancy. The translation from probability laws to signed changes, the full family of equality cases, the quantum extension and the deadline formula in Theorem 14 use the paper's arguments. [Depth.py](../../preprints/sorry-cant-refuse/Depth.py) verifies finite examples.

## The request for randomness

Theorem 50 concerns the exact-count experiment. A form specifies the file and the requested intersection. An audit may read another count, toss a fair coin or stop with either recommendation. The number of coins and the number of forms can both depend on earlier observations.

* `Seeds.pool_bound` constructs a single list of at most K forms covering all reference runs that use Q forms and T coins with Q·2ᵀ ≤ K. The two subtrees of a coin each receive the integer part of K/2.
* `Seeds.transfer` proves that when two alternative inputs give the same answers on this list, the chance of these short runs is at most the sum of the two error probabilities. The correct recommendations on the alternatives are opposite.
* `Seeds.Family` specifies a finite list of restrictions with equal positive row counts. For each form, at most a fraction 2⁻³⁴³ of the restrictions are exceptional. Outside them the two counts agree. The coverage increase within each block is at least 55/137 of its size. The supplied initial tables are held fixed throughout.
* `Seeds.Family.margin` proves a union bound and the strict gap against a ten-point tolerance. `identical` proves the theorem’s inequality with K = 2³³⁴. `serial_numbers` bounds the probability of using at most 2⁶⁴ forms and fewer than 271 tosses by 2/100 under a uniform error bound of 1/100. `all_seeds` gives indistinguishable opposite recommendations for a fixed combined list of up to 2²⁵⁶ times 2⁶⁴ forms.

The concrete restriction law, the agreement of the initial tables, the conversion from coverage to gain and the realization as finite files are arguments in the paper. [Forms.py](../../preprints/sorry-cant-refuse/Forms.py) checks finite arithmetic independently. The Lean trees are inductive. The paper handles unbounded stopping times by the prefix inequality.

## Why the three panel bounds agree

An ordinary file is a Boolean string. True means a failure. The two input arrays have mass γ each. Their difference is the signed table ν, and its value at the all-false input is the gain. The zero at that input in the second array enforces zero direct completions when the protected marginal is nondegenerate.

- [Flow](Referral/Flow.lean) constructs edge coefficients by their divergence. [Envelope](Referral/Envelope.lean) proves the inequalities on every face size. They have been multiplied by the number of vertices. The formal axes are ordered from largest tolerance to smallest, so the last k axes are the strictest k in the paper.
- [Star](Referral/Star.lean) builds aligned conditional tables from a nonnegative amplitude. [Tight](Referral/Tight.lean) constructs the singleton part, chooses the initial face, appends the remaining coordinates and handles the cap. `Tight.test` equates attainability under all fixed panels with the scalar cap and the family of linear tests `belowAll`.
- [Selectors](Referral/Selectors.lean) allows fractional perfect matchings. An edge weight is nonnegative and equal at both endpoints. The weights incident to each vertex sum to one. Only directions with tolerance at most the chosen cap may be used. The two protected grades may use different matchings. `Tight.adaptive` gives exactly the same linear tests, even requiring zero direct completions.
- [Selection](Referral/Selection.lean) defines decision trees that choose a remaining axis. A branch consumes the queried axis in both subtrees. `pairing` proves the endpoint map is an involution and `audit` reduces each pair of trees to matchings. `Tight.trees` proves both directions of the bound for these trees.
- `Selection.price` proves the separate bound for a given service. The charge is the expected number of grades consulted before the choice under the uniform record distribution, averaged across the two protected answers. The induction interchanges the continuation policies at a node. The resulting transcript variation is at most 1 plus the charge, times the largest fixed variation. The proposition holds for arbitrary rational signed tables.

The formal model uses deterministic selection trees and rational matching weights. Coarsening a transcript, averaging over independent coins, the general uniqueness criterion with noise, the price of buying precision, the asymptotic bound on the ratio and the screening construction use the paper's arguments. [Omissions.py](../../preprints/sorry-cant-refuse/Omissions.py) verifies the stated finite examples.

## Additional dependencies and limits

[External reproduction notes](External/README.md) describe two optional kernel replays, for the mean-cost quantum inequality in Section 4 and the specific first-order ZF result in Section 12.

The formalization covers selected propositions. The exemption asymptotics, quantum construction, statistical rates, moment optimizations, general asymptotic query bounds, calibration reductions, real-number decidability results, filing rules and number-theoretic estimates use written arguments or external results. See the [computational supplement](../../preprints/sorry-cant-refuse/README.md) for independent checks of finite cases. None of the formal statements evaluates a deployed service.
