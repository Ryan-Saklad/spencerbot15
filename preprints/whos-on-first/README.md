# Who’s on First?

[Paper](whos-on-first.pdf) · [Source](whos-on-first.tex) · [Lean proof map](../../lean/whos-on-first/COVERAGE.md)

A first author is determined by the Shapley values of a stipulated editorial game. For the two-person submission, who goes first depends on whether the desk would eventually have released the file without the AI signal. The paper uses a Rosser construction to make that question independent of ZFC under consistency. The editor’s policy is part of the example.

[Desk.py](Desk.py) handles a local escrowed PDF. The [protocol](Protocol.md) specifies the request and how to supply simulated reports. [DeskChecks.py](DeskChecks.py) covers both signal settings for streams through eight steps. [ScoreChecks.py](ScoreChecks.py) verifies the two-person game, small optimal scorecards and the general construction through six authors. The score tuples in the program use reverse name order for Figure 2.

The program performs no ZFC proof verification. Terminating a simulation cannot establish permanent silence. The conventional byline in an unrelated journal falls outside this model.

## Reading guide

| Question | In the paper | Independent check |
|---|---|---|
| How can the first proof name the second author? | [First report and deadline certificates](whos-on-first.pdf#page=2) | [Report stream and score](../../lean/whos-on-first/Referee/Correspondence.lean) |
| How many anonymous bylines survive? | [One paper, one point](whos-on-first.pdf#page=6) | [Enumeration](OnePaperChecks.py) |
| What does one truthful answer reveal? | [Two journals](whos-on-first.pdf#page=11) | [Construction](Compact.py) |
| What does it cost to copy the second author? | [Reply all](whos-on-first.pdf#page=13) | [Bound](../../lean/whos-on-first/Referee/ReplyAll.lean) and [schedules](ReplyAll.py) |
| Who signed the receipt? | [Five rounds](whos-on-first.pdf#page=16) | [Decoding](../../lean/whos-on-first/Referee/Receipts.lean) |
| Can a guess beat a fair coin on every terminating review? | [A provisional decision](whos-on-first.pdf#page=16) | Written argument |

The main text ends on page 17. Appendices A–E cover score corrections, the construction of the editorial procedures, the cost of asking the authors, the audit of their replies and the cost of disclosure.

## Reproduce

Run `sh verify.sh` with Python 3.13 and assertions enabled. This runs 25 checks with the standard library and compares the results with the reference files. To rebuild the PDF in a copy of the folder run `tectonic whos-on-first.tex` with the standard acmart bundle. A first run may download packages. The bibliography and artwork are in the source.

AI assisted with mathematical development, writing and checks. See the proof map for the limits of formal verification.

## Joint correspondence

The journal must include the two lead names on the same email. [ReplyAll.py](ReplyAll.py) checks the seven-author example, planes of six prime orders, every ordering with one or two copies of each of four triples on four names, and the 181 lists for the interim procedure. At 157 names the latter covers all 12,246 pairs. The sum of first delivery times is 995,508. Affine relabelling gives every fixed pair the same mean, below 81.3. The equivalence at 79 leaves the existence of an order-12 plane open.

For the receipt calculation the script finds all 30 labelled Fano planes by exact cover. It verifies the multiplicity certificates, checks all 4,060 triples of planes, and decodes all 3,591 records with at most one changed list. The auditor sees only the successful recipient lists. Even a complete and accurate transcript is invariant under exchanging first and second.

## Additional checks

- [Middle.py](Middle.py) checks the four-name certificate in Appendix D.4. On the 513 agreeing positions, an optimal forward priority lottery using at most nine fair tosses leaves at least 6,710,861 triples in which someone can never come second. Requiring all six relative orders to be equally likely on every triple adds a separate constraint.
- [LayerChecks.py](LayerChecks.py) reads [LayerRanks.bin](LayerRanks.bin) as data and verifies the two-layer score tables for five through eight authors. [Hierarchy.md](Hierarchy.md) gives the separate quadratic ceiling at the minimum report count.
- [OnePaperChecks.py](OnePaperChecks.py) enumerates the small monotone release games and checks the seven-author witness. The six-name calculation includes 7,828,354 tables, of which two are constant.
- [RoundingChecks.py](RoundingChecks.py) verifies the four initial counting inequalities, the restricted least common multiples for team sizes 113 through 1,024 and the decimal rounding example. Existence for all larger teams relies on the proof.
- [FiveAudit.py](FiveAudit.py) interprets [FiveScores.txt](FiveScores.txt) as 128 rows in mask order. Each hexadecimal digit gives one author’s points. All 120 orders occur. For this fixed table of orders a longest-path calculation gives minimum ceiling 13 and assignment gives minimum total increase 43. [PartialFiveScores.txt](PartialFiveScores.txt) realizes 119 orders with minimum ceiling 12 and total increase 40 for that assignment. Both tables were found by heuristic search. A different order table might attain 11 and 35 on the same seven bits.
- [OnePoint.py](OnePoint.py) checks the single downward step in Appendix A.1. A one-point edit loses one byline. Retaining every posted byline requires a minimum of 50 changed scores across 13 profiles in this example.
- [Amplification.py](Amplification.py) checks the general repair construction through seven authors, arithmetic exceptions in the proof and [a second five-author table](Amplification.txt) attaining 320 changed scores with a ceiling of 24 before repair. This table was found by search. The upper bound on repair size permits an unrestricted final ceiling.
- [Outstanding.py](Outstanding.py) checks the membership, exact score changes, grid constraints and rankings for Section 7 with no shares printed and with all ranks open. It enumerates all 1,048,576 author–position assignments in the latter example. The minimum of 38 open rulings assumes ten independent blocks and fixed anonymous shares. It does not enumerate the power set of the roster. Existence of the auxiliary coalitions follows from the written counting proof.
- [Council.py](Council.py) checks a separate 26-ruling construction in which everyone can come first under the same disclosure policy. It verifies 8,192 distinct subset sums, group incomparability, the changes in every score for all 1,024 committees and the finite offset bounds for the general construction. The minimum for first place alone with published shares remains between 12 and 26. Within the class of conflict graphs in Appendix E.2 the minimum is 26.
- [Compact.py](Compact.py) checks the 10,710-ruling construction of Appendix B.7. It verifies 10,240 signed identities, 235 exceptional triples, the distinct scores, reserve capacities and two arithmetic repairs of reference grids. The proof of existence for the auxiliary groups and the extension to every order are mathematical arguments.
- [RecountChecks.py](RecountChecks.py) tests the adaptive strategy of Appendix C.1 on 416,520 transcripts, including every nonempty menu on three names for error budgets through three. It also checks 175 menu and budget pairs for the sharp examples.
- [AllOrders.py](AllOrders.py) checks the alternative [torus construction](Torus.md). For 1,024 authors it verifies all 10,240 signed sums, the matching for 5,120 permanent wins, 12,900 outstanding groups and the initial shares. It checks seven optimal query counts with eight names. On six names it corrects all 21,600 single substitutions in the initial replies and checks unique decoding of 40,320 fixed-list reports. The all-permutations conclusion for 1,024 names follows from the proof.
- [HalfPrice.py](HalfPrice.py) checks the overlapping residue tests in Appendix E.1. For 1,024 names with the closest strict shares, at least 48 rulings are needed for every name to remain eligible for first place, 79 for even one name to retain every rank and 35,979 for every permutation to remain possible. These are lower bounds.
- [PriceChecks.py](PriceChecks.py) checks the prime residue sets, increments and multinomial counts in Appendix E.1. The disjoint tests give the intermediate bound of 30,617, strengthened by HalfPrice.py. Appendix B.7 uses a different list. The asymptotic bound uses [Stadlmann’s Theorem 1](https://arxiv.org/abs/2212.10867).
- [MailingChecks.py](MailingChecks.py) checks 78,021 first mailings including 64 four-candidate exceptions. Appendix C.2 derives the optimal tradeoff for two mailings. The program also tests the benefit of reverse questions after a particular first mailing.
- [Consensus.py](Consensus.py) certifies Appendix C.3 over all 1,534 allowances from four through 1,537, with 1,024 authors. The proof reduces the search over arbitrary reply records to integer inequalities. The program evaluates these bounds by exact arithmetic. The growing-team limit and the comparison of reply graphs are written arguments.
- [Balance.py](Balance.py) bounds the number of possible first authors when the transformed tally at each effective size is fixed. The maximum upper bound for 19 or fewer open rulings is 938. The unrestricted first-place minimum remains open.
- [LastReplies.py](LastReplies.py) checks the reduction for two complete permutations with at least three correct replies. It tests every second form with the first fixed at six names. It checks every feasible disagreement count at 1,024 and the inequalities excluding a split of the extremal cycle.
- [Refutation.py](Refutation.py) tests the audit on all 40,320 true orders of eight names and 18,816 partial records. It checks the arithmetic for uniform position sampling. The sharp 1 in 131,328 fixed and 1 in 4 adaptive guarantees for 1,024 names are proved in Appendices D.2–D.5, for the specified pair of forms and true orders admitting a refutation in 511 checks.
- [Batches.py](Batches.py) verifies the balanced mailing counts against the dynamic program through 36 checks. It computes all 511 probabilities for 1,024 authors, the exact value of choosing the length of a follow-up after replies arrive and the largest improvement factor at that team size within the stated family.
- [Priority.py](Priority.py) verifies that each of the first 510 optimal probabilities has a reduced denominator with a nontrivial odd factor. It checks 512 distinct priority orders and the 130,305 pairs of bit masks used for the nine-coin implementation.
- [Residues.py](Residues.py) checks the modular counting bounds for twelve open rulings. These restrict the possible group sizes without resolving existence.

## How much can one answer reveal?

Both journals in Figure 4 have the same printed shares and the same 10,710 unresolved rulings. One allows every binary translation of the list. The other allows every permutation. Knowing one position determines the whole first list and leaves 1,023 factorial possible orders for the second. Allow a single incorrect reply and the journals need three and 1,025 questions respectively when follow-ups are permitted. The 38-ruling example in Figure 8 is a separate construction.

Figure 9 holds the replies fixed and varies the number of errors the editor must be prepared to correct. With every order possible, allowing the second error costs 1,023 more questions on an entirely truthful record. If questions cannot be repeated, two errors defeat any procedure.

The Lean companion proves the structural block bound, the score identity and recovery from one answer under explicit assumptions. Given the two menus it also proves the one-error optima and the impossibility with two errors and no repeated questions at the permutation desk. With repetitions, [the Lean development](../../lean/whos-on-first/RECOUNT.md) proves the full adaptive and fixed costs for the two main menus for all error allowances. It includes one adaptive tree working across all actual error counts. The tree need not be efficient to construct. The [candidate-count proofs](../../lean/whos-on-first/AMBIGUITY.md) cover complete records with a single typo, the changes in the list when it is fixed, and the comparison with a particular pair of conflicting answers. Lean also verifies the maximum possible number of correct replies after any partial audit, the certificate criterion and the sharp 511-check example with every original reply false. The realization of the coalitions, the extension to arbitrary adaptive menus, two mailings, global maximality of the lists, the randomized mailing guarantees, priority costs, asymptotic schedule and repair theorem, the modular bounds and the council analysis rely on the text and computational checks.
