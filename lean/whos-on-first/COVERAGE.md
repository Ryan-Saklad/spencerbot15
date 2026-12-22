# Referee · Proof coverage

Numbers refer to the [manuscript](../../preprints/whos-on-first/whos-on-first.pdf). The Lean statement controls the scope of each result. Each proof depends on the hypotheses shown in its type.

## The contribution statement under intervention

[Desk.lean](Referee/Desk.lean)

The candidate action is the direct release request. F denotes whether the fallback would deliver on its own. Its truth is left undecided.

* `same_register` compares both contexts, every request clamp and every output clamp. The empty hold invokes the ordinary equations.
* `coarse_iff` and `speculative_iff` identify causation with failure of the fallback. `refined_iff` proves modified actual causation unconditionally for the desk with an intervenable release relay. Holding the relay at its actual value disables the alternative route.
* `filtered_exact` shows that equation-consistent witnesses restore the old question. `robust_iff` characterizes causation in every model satisfying the response laws.
* `distinction` assembles the comparisons before any proof-search assumptions enter. The question asked of the referee stays fixed.

* `attribution` identifies the AI designation with the coarse causal verdict and the editorial designation with fallback success. The routing function is noncomputable.

The theorem concerns the byline rule in the manuscript. It makes no claim about who composed the file.

The lemma `first` computes both orders of joining the submission game, proves that the higher Shapley value picks this same author, excludes ties and checks total credit.

## The fixed proof search

[Race.lean](Referee/Race.lean)

At stage n, `scan` has inspected codes 0 through n−1. A malformed proof or an unrelated conclusion leaves the register alone. The first report of R releases the file. The first report of ¬R permanently blocks release. If neither appears, the register remains open. With the direct signal enabled the file is available at stage zero. The intervention switches only that signal.

## Checked claims

* `scan_none`, `scan_some`, `first_unique` and `locked` establish the exact finite semantics and persistence of either decision. `genuine_iff`, `necessary_iff` and `every_deadline` connect the first positive report, counterfactual necessity and agreement at every standard finite deadline.
* `same_prefix` and `open_prefix` show what follows from a finite observation of a waiting search. Both eventual answers occur among unrestricted streams extending that observation. These alternative streams need not encode consistent theories.
* `enumerate` traverses pairs of natural numbers by diagonals. `fair` proves that every pair of referee and local proof index is reached. `Archive.scheduled` and `Archive.panel` turn a family of proof enumerators into one ordered stream. A checker returns at most one conclusion per code.
* `Panel.first_contradicts` turns a first report of either sign into a contradiction in its own issuer. A positive report witnesses a release. A negative report proves a permanent block. The diagonal equivalence then gives the opposite of the issued sentence. This argument needs each referee to reason about the common schedule, including other issuers' checks.
* `Panel.result` gives operational necessity, neither sign provable in any participating theory, and a proof in every theory of each standard finite deadline. It uses separate consistency at R. Joint consistency and general soundness play no role. `single_referee` gives the one-theory case.

## Scope

`Trace` describes the object theory's proofs of the initial register, concrete checker outputs, the transition, finite safety, permanent blocking, and the consequence of a positive witness. `Links` transports proofs across the diagonal equivalence. The more specific modules `Referee.Bridge` and `Referee.Arithmetic` derive these obligations from syntax, elementary logic and numeral computations.

`stronger_changes_stream` keeps the old mechanism fixed while comparing its reports with a checker for a theory deciding the old sentence. `rebound_differs` concerns two sentences in a common language under one proof relation. Reinterpreting the same predicate symbol changes the instance and requires care when comparing sentences. `independent_extensions` also assumes the two indicated deduction rules for the extensions. None of these results constructs an enumeration of all consistent theories.

## The diagonal sentence

[Diagonal.lean](Referee/Diagonal.lean)

`Referee.Diagonal` constructs the sentence that the referees look for. The construction uses a fixed language with one proof predicate. Its intended interpretation is that the scheduled check at the first argument produces a proof whose conclusion has the second argument as its code.

## What Lean proves

1. `Formula.injective` proves unique coding of syntax by natural numbers. Terms and formulas have prefix encodings. Token zero is reserved for the free parameter and never occurs inside a numeral or bound index. `subst_code` proves that replacing every zero in the unpacked stream by a numeral and packing it again implements substitution. `neg_code` proves the analogous fact for prefixing negation.
2. For a formula F with at most the distinguished parameter free, `template F` is θ(x) = F(Sub(x,x)). The finite expression `diagonal F` is θ(⌜θ⌝), where the corners denote a numeral for the syntax code. `diagonal_closed` checks scope. `diagonal_lemma` derives the object theory's proof of D ↔ F(⌜D⌝) for D = θ(⌜θ⌝). Its key step computes Sub(⌜θ⌝,⌜θ⌝).
3. `target` says there is no index i proving the supplied sentence at which every earlier check missed both that sentence and its negation. `R` is the diagonal of this target. `S` uses literal numerals for the codes of R and ¬R in the same test. `closed_R`, `closed_S` and `distinct_codes` establish closure and separation. `fixed_point` derives a proof of R ↔ S. `to_R` and `to_neg_R` transfer proofs of S and ¬S to the corresponding conclusions about R.
4. `holds_S` and `holds_R` separately establish the intended reading over the standard natural numbers for any interpretation of the binary proof relation. A proof of R at i counts as first exactly when no earlier j proves R or ¬R. A checker that returns at most one conclusion per index excludes ties.

## Assumptions and limits

`Theory` requires provability of each concrete numeral computation for the two syntax functions, replacement of equal closed terms in a scoped formula, transitivity of biconditionals and transport of proofs and refutations across a biconditional. These hypotheses apply uniformly. No field assumes the fixed point or any verdict of a referee.

The syntax functions and proof relation are symbols of an expanded language. Instantiation in a particular arithmetic or set theory requires their definitions, a coherent coding of that theory's proofs and justification of the theory interface. The proof predicate must refer to the same scheduled checks as the policy. Comparing two different panels in a common language also requires retaining the appropriate definition for each predicate. This module leaves that interpretation, proof enumeration, internal verification of finite traces and consistency to the application. It gives no construction of a ZFC proof checker and makes no assumption of general semantic soundness.

## One sentence and one release procedure

[Bridge.lean](Referee/Bridge.lean)

`Referee.Bridge` uses the actual scheduled proof conclusions for the interpretation of the binary proof predicate. `proof_iff` relies on injective formula coding. The checker cannot report both R and its syntactic negation at the same index.

* `bounded n` is a closed formula saying that no first positive report has index less than n. `finite_meaning` identifies its standard interpretation with the result of the two interventions at stage n.
* `sentence_meaning` identifies the standard interpretation of the explicit diagonal sentence R with eventual necessity for the same checker.
* `desk_meaning` equates that interpretation with the coarse causal verdict, the filtered refined verdict and the verdict common to every model in the desk class. The unfiltered refined verdict holds unconditionally. These equivalences precede any consistency assumption.
* `desk_result` combines the diagonal construction with the simultaneous proof search. Every stage stays open. The sentence is true in the standard interpretation, each referee leaves both signs unproved, and every referee proves every standard deadline separately.

`Family.lists` states that the supplied checkers enumerate exactly the syntactically provable conclusions of their respective theories. `Internal` fixes each deadline sentence to the displayed formula and supplies the individual trace derivations. `Referee.Arithmetic.internalize` constructs this interface from more elementary hypotheses. `SeparateConsistency` forbids each individual referee from proving both signs of R. No concrete foundation or proof enumeration is certified here.

## Deriving the proof obligations

[Arithmetic.lean](Referee/Arithmetic.lean)

The main theorem is `Referee.Arithmetic.result`. It yields the simultaneous causal and independence conclusions of `Bridge.desk_result` without assuming any register transition, any permanent-block principle or any deadline theorem in the object theories.

## Assumptions

The family supplies the proof enumeration and the elementary syntax and equality rules of `Referee.Diagonal.Theory`. Each participating theory satisfies three additional conditions.

1. `Ground` requires a proof or refutation of each individual checker atom at numerals, according to its actual computation. The atom asks whether one scheduled check prints a specified conclusion. The requirement covers checks assigned to other referees.
2. `Consequence` allows inference from a finite list of proved closed formulas to a closed formula valid under those premises in every weak order structure described by `Model`. The only order conditions are that nothing precedes zero, the cut at numeral n+1 adds precisely numeral n to the previous cut, and any two elements are comparable. The proof relation and syntax functions are uninterpreted in this rule. Its domains can contain elements above all numerals.
3. `SeparateConsistency` rules out proofs of both R and ¬R by one participating theory.

The finite consequence rule is a hypothesis on the proof systems. Lean does not establish a completeness theorem for an underlying calculus, verify a checker for a particular foundation or prove that any such foundation is consistent.

## Proof

`record` derives the actual input sentence for a tick. `state` gives explicit formulas for an empty register, a first positive witness before n, and a first negative witness before n. A negative witness includes the absence of a positive report at the same index. `Model.advance` verifies every transition. `Model.permanent` compares any proposed positive winner with a negative winner. The earlier report defeats the later one and the same-index case is excluded. This rules out even a putative winner above all numerals.

`derive` uses only zero, one or two premises at each application of the finite consequence rule. It produces the full trace interface. The permanent-block invariant already proves the global sentence S. `internalize` applies the argument to each referee.

## Why individual deadlines do not suffice

`enlarged` adds a point above all standard numerals and places a positive report there. `enlarged_ground` proves agreement with the scheduled checker on every numeral query. Assuming the real stream has no decisive reports, `gap` shows that every bounded sentence holds while R fails. This is a model of the weak order assumptions and the individual checker facts. It need not satisfy the full theory of any referee.

## Author order from positive bits

[Order.lean](Referee/Order.lean)

`Referee.Order.optimal_scores` proves that b bits suffice for monotone, tie-free scores realizing all strict orders of k authors exactly when b ≥ ⌈log₂(k!)⌉. Zero or one author requires zero bits. Three authors require three bits and four require five.

## Counting and attaining orders

A profile assigns a Boolean to each bit. A ranking assigns each author a distinct position from 0 through k−1. Larger positions appear earlier. `Ranking.onto` proves that every position is used.

`profiles` and `rankings` give explicit bijections with the first 2ᵇ and k! natural numbers, respectively. The latter construction chooses the first author's rank and renumbers the remaining positions around that gap. `decoder` reads the binary index modulo k! and reconstructs a ranking. `decoder_onto` proves that every order occurs if 2ᵇ ≥ k!. `lower_bound`, `width_iff` and `optimal` prove exact minimality.

The lower bound also applies to arbitrary scores. `unique_order` proves that two rankings displayed by the same scores coincide. `score_lower` therefore needs only a profile displaying each ranking. It allows ties on unused profiles.

## Scoring during discovery

For author i and profile S the score is (k−1)|S| + rᵢ(S). The common term preserves the ranking. A strict enlargement of S increases the common term by at least k−1, enough to offset the largest possible drop in rank. `strict_ranking`, `no_ties`, `monotone` and `all_orders` verify these claims.

`running` starts each author at their initial score and adds natural-number increments. Their accumulated score agrees with the formula at every stage. `stable_profile` and `eventual` show that if bits only turn on and exactly the final positive bits are eventually observed, all accumulated scores stabilize together. The proof supplies no test for knowing when the last discovery has occurred.

This is a finite combinatorial theorem. Realizing every order across possible profiles makes no assertion about the independence or consistency of any logical family of bits. A single run need not visit every order.

## The credit limit

[Credit.lean](Referee/Credit.lean)

`Referee.Credit.lower` and `Referee.Credit.sharp` prove both parts of the credit-limit theorem for every k ≥ 2. A system is `Valid` when scores are nonnegative integers, adding positive reports never reduces a score, ties never occur, and every strict author order appears somewhere. The greatest final score is `cap`. The sum of individual increases from empty to full is `extra`.

## Lower bounds

`endpoint_gap` puts any prescribed author last and a distinct author first. A strict order of k integer scores separates their scores by at least k−1. Monotonicity thus compares the initial score of the first of these two authors with the final score of the second.

Let A and B be the initial leader and runner-up scores. Every other author must finish with at least A+k−1. These k−1 distinct scores and A ≥ k−1 give the cap bound 3k−4.

For each nonleader, subtract their initial score from B and subtract A+k−1 from their final score. Both lists contain k−1 distinct nonnegative integers. `spacing` proves the triangular lower bound on each sum by removing one maximum at a time. Including the leader's required final score of at least B+k−1 yields `extra` ≥ k(2k−3).

## Attainment

For b ≥ 2, `sharp` constructs one table attaining both bounds whenever the middle binomial coefficient is at least k!−2. `layer_length` counts the layer by Pascal recursion. `layer_distinct`, `unassigned_length` and `assigned` verify that the table has room for each order other than the two reserved endpoint orders.

The Lean witness uses a simpler middle score than the manuscript's pointwise minimum. Author 0 starts first with k−1 points and finishes last with 2k−3. For a desired rank vector, add k−2 to every rank, increasing that offset to k−1 exactly when author 0 ranks last. `fits` verifies the resulting vector lies between the endpoints. Both formulas attain the same optimal costs.

## Simultaneous small examples

The following statements verify the companion score tables using kernel reduction. `Samples.sound` converts each finite check into the full quantified validity conditions via the binary and factorial numberings of `Referee.Order`.

| Theorem | Authors | Reports | Cap | Additional points |
| --- | ---: | ---: | ---: | ---: |
| `Samples.two_optimal` | 2 | 1 | 2 | 2 |
| `Samples.three_optimal` | 3 | 3 | 5 | 9 |
| `Samples.four_optimal` | 4 | 5 | 8 | 20 |

These examples attain the bit minimum at the same time as both score minima. The general attainment theorem may use more reports. The module concerns finite scoring rules and makes no assumptions about logical independence or the behavior of proof checkers.

## One selector for a menu of games

[Selector.lean](Referee/Selector.lean)

`Referee.Selector.Panel.realization_iff` identifies the exact restriction on a finite list of Boolean games. Every listed game must include every winning coalition of game zero. Conversely, if that inclusion holds, one journal has game zero as its standard outcome and has exactly the listed games as its nonrefutable joint outcomes. On an arbitrary coalition domain the statement applies to every finite list of coalition queries. On a finite domain one list can contain the entire truth table.

## Operation

The menu has indices 0 through r. At stage n the journal has inspected the first n scheduled proofs. The first proof of the negation of title i permanently selects i, including when i is zero. If there is never a report, zero is the outcome. All coalitions use the same ordered search. A default winner receives the file immediately. Other coalitions receive it once the selected game grants it.

* `selection`, `represents`, `irreversible` and `preserves_upsets` establish unique selection, exact eventual release, persistence of release and preservation of upward closure at each stage.
* `online_iff` gives a separate operational characterization for arbitrary report streams. A release on the silent stream uses a finite prefix. Extending that prefix by a late selection cannot undo the release.
* `witnessed_subset` proves the corresponding logical necessity without changing the actual stream. A referee able to prove each witnessed release can refute any proposed table that omits one.
* `Universal.all_upsets` enumerates all binary tables on a finite domain with a decidable relation. It realizes exactly the upward-closed extensions of the default. `Universal.exact_tables` permits any decidable additional filter that accepts the default, for instance boundary conditions on the empty and full coalitions. The construction reserves a default title and may repeat games.

## Simultaneous self-reference

The syntax and proof schedule come from `Referee.Diagonal` and `Referee.Race`. This module gives the binary proof predicate a tagged query convention. A catalog is a conjunction of open title templates. The query for entry j uses the catalog code with j leading syntactic negations. These negations encode an index. The requested conclusion is a single negation of the jth template with the original catalog code substituted into it. `tag_unique`, `special` and `lookup` verify this convention. Each title includes a reflexive numeral equality so the entries are syntactically distinct.

A nonzero title asserts that its refutation was first. Title zero asserts there was no nonzero winner. The formulas explicitly exclude a simultaneous competing conclusion at the winning index. The ordinary checker already prints at most one conclusion per index. The extra clause also makes exclusivity hold in the weak order structures used for logical consequence. `proves_partition`, `unique_outcome` and `standard_read` establish exhaustion, exclusivity and exact standard meaning.

`prefix_facts` collects a finite set of closed proofs of the actual numeral computations. `forced` shows that a first refutation of title i would let every referee prove i's title. Its own issuer would therefore be inconsistent. `Panel.silent`, `Panel.actual` and `Panel.nonrefutable` yield the default standard outcome and nonrefutability of every title in every participating theory. With at least two titles, `Panel.independent` also gives nonprovability of each. `Panel.deadline` proves the absence of any report before each fixed standard deadline.

## Scope

The `Family` supplies a common archive whose checkers enumerate the participating theories' provable formulas. `Panel` assumes separate consistency at the title sentences, each theory's ability to verify or refute individual tagged queries at numerals, and the finite consequence rule of `Referee.Arithmetic`. The tagged proof predicate has a different interpretation from the direct conclusion-code predicate in `Referee.Bridge`. A concrete foundation still needs a defined checker, the query translation, the verified numeral computations, the specified proof rules and the consistency assumptions. The scanner is executable given the underlying checker and Boolean games. No joint consistency, general semantic soundness or effective enumeration of all consistent theories is used.

`Panel.exact_menu` concerns nonrefutability of whole conjunctions of release and nonrelease literals. `Panel.separately_consistent` and `Panel.menu_consistent` use the indicated deduction rule for adjoining one axiom. `Panel.exact_extensions` gives the full equivalence under both directions of that rule. The construction gives separately consistent alternatives under these hypotheses. It does not claim that one standard run visits the alternatives.

## Further results in the manuscript

The fixed byline assignment problem, the anonymous-share enumeration and denominator arguments, the first-author-only bounds and constructions of Section 7, and the counter bounds have written proofs. The Lean selector can be used with a suitable menu. It does not establish the existence of the menus in those constructions.

## Section 7, independent switches and every rank

The structural lower bound is `Referee.Blocks.lower`. Its ten-switch specialization `Blocks.ten` gives 38 outstanding groups for 1,024 names. The 38 groups are organized in **ten** blocks. A block is a single switch controlling one or more linked rulings. The results here concern part 3 of the almost-complete-record theorem. Parts 1 and 2 ask only about first place and have different hypotheses.

### Why the increments must be symmetric

[Balance.lean](Referee/Balance.lean) uses an alternative to the manuscript's argument by uniqueness of the subset-sum generators. It considers one switch at a time. Scores are translated to have minimum zero and multiplied by a common denominator. Write `dₓ` for the nonzero change for name `x` when the switch is turned on. List all settings of the remaining switches.

`Balance.Slice` specifies the two permutations used by the proof.

* For each name, the concatenation of its off scores and on scores is a permutation of the published list. That list has a single minimum. This is the row condition from visiting all ranks in exactly as many settings.
* For each fixed setting of the other switches, turning on this switch preserves the multiset of scores across names. This is the column condition.

The scores in each pair are nonnegative and differ by the fixed step. Neither permutation assumes that the steps of different names are related.

Let `P(n)` count copies of score `n` in the published list. All score pairs for a given name have the same gap `a = |dₓ|`. The count `H(a,n)` of pairs with upper endpoint `n` vanishes for `n<a`. For `n≥a` it equals `P(n−a)−H(a,n−a)`, since the lower endpoint must be `n−a`. In particular `H(a,a)=1`. This is `upper`.

The off count minus the on count at score `n` is therefore `sign(dₓ)(P(n)−2H(a,n))`. The column condition makes its sum over names zero. At the minimum this says the signs sum to zero. Removing the common term leaves zero signed sum of `H(a,n)` at every level. In `Slice.bounded`, a test function supported through magnitude `n` can be reduced to one supported strictly below it by subtracting a multiple of `H(·,n)`. Induction gives zero signed sum for every finitely supported test. `Slice.symmetry` takes the test supported at one magnitude and proves the counts of steps `t` and `−t` are equal for every integer `t`.

### The only possible pair

[Pairs.lean](Referee/Pairs.lean) works with the four cell counts `u,v,w,z` for neither group, left only, right only and both. The groups are distinct, nonempty and proper. Their sizes are `v+z` and `w+z`. Let `c,d` be their weights. Up to a common shift the four contributions are `0,c,d,c+d`. `freq_of_cells` computes the resulting histogram from the actual two membership flags. The weight rule assumed in `Weights` is positivity on proper sizes and equality precisely at identical or complementary sizes.

* `equal_weights` proves `c=d` from symmetry and absence of zero steps. The proof handles unoccupied cells explicitly. With distinct weights the opposite of each occupied value has to occur among the other cells. Those pairings force equality of the outer cell counts, so the two sizes are complementary.
* `classified` gives the only possible counts at population `4a`, namely `(2a,a,a,0)` or `(0,a,a,2a)`. Every occupied step doubled is either the weight at size `a` or its negative. Thus even unrelated two-group blocks would have the same step magnitude for every name.

[Blocks.lean](Referee/Blocks.lean) counts the groups using one reference name. The inputs in `Blocks.Desk` are listed here to make the interface explicit.

1. A distinct list of blocks, a reference name on the roster and the paired score data `Slice` for each switch.
2. For the reference name, a list of scaled contributions for each block. Each entry is odd, their sum is the block increment, and that increment is even. `parity` and `min_size` then give either two groups or at least four per block. The manuscript's half-grid calculation supplies the odd and even inputs after doubling.
3. For a two-group block, a `Pair` whose four-cell histogram equals the actual step histogram. `freq_of_cells` is the bridge from the membership calculation. The desk interface takes this histogram relation directly.
4. For the reference name, the four scores on a face spanned by two distinct switches are distinct. In additive coordinates these are `t,t+dᵢ,t+dⱼ,t+dᵢ+dⱼ`. This follows in the paper from visiting every rank once and excludes equal and opposite steps alike.

`pair_step` combines the slice and cell results. The face condition excludes a second pair. `count_lower` proves the resulting bound by induction on the list of switches.

### Recovering the name

[Byline.lean](Referee/Byline.lean) defines a most-significant-bit-first encoding, with zero-based author and position numbers. `below`, `restore` and `numbered` prove the conversion laws. For the figure and the printed byline, add one to both numbers.

The input coefficients are positive integer-scaled versions of the paper's `cⱼ`. The initial common mean has been subtracted and the scores doubled. For a coalition of size `r` and weight `c`, `term` uses `c(k·membership−r)`, so the code works in units multiplied by the population `k`. The two actual first-bit groups use weight `2c₁`. `first_pair` gives their net effect. `quartet` proves cancellation of the extra names for either cell letter, either sign and either extra-membership flag. `filing_system` sums all the contributions for an arbitrary number of bits. The result is the initial score at the bitwise XOR of the name and the switches, multiplied by the population.

`dominates` derives dominance over all subsequent coefficients from a positive final coefficient and a factor of at least two between consecutive coefficients. `earlier` proves that increasing binary position is precisely decreasing score. `assigned` and `at_position` show that positions and occupants are inverses. `published` gives the same score at each position for every switch word. `any_name` gives exactly one setting for each name and position. `whole_byline` recovers every other position from one such observation. `seven_thirteen` checks the manuscript's fourth example, including the recovered switch word 710 and the authors in positions one, two and 1,024. `matches_lower` verifies that the pair and quartet count equals `4b−2`.

### Boundary of the verification

The lower bound starts with slices, the face condition, scaled parity and the stated rule for equality of weights. Lean does not derive those inputs from the Shapley denominator or a ZFC game. On the construction side the score calculation is pointwise for every membership assignment of the specified form. The cell sizes, cyclic intersections, existence of incomparable reserved groups, admissible score grid, coefficient ratios for the particular binomial weights and realization of the initial shares by a monotone game use the manuscript's arguments. The proof covers the structural lower bound, the pair and quartet score formula and name recovery. It does not by itself construct a journal with the 38 prescribed rulings.

## Section 7, one incorrect confirmation

The one-error result concerns the query stage. The editor is given the set of possible bylines and one of them governs the entire interrogation. The translation desk admits every XOR translation of a binary word. The permutation desk admits every permutation. The proofs begin with those two possibilities. Constructing particular journals with equal public data and these exact sets of possible bylines is a separate manuscript argument.

### Questions, replies and trees

[Questions.lean](Referee/Questions.lean) defines a deterministic decision tree. A node chooses one question and can use the answer to select an entirely different subtree. A leaf returns the full name-at-position function. A reply must be a name or position in the same finite domain. Positions and names are zero based. The Boolean tag `false` requests a name by position and `true` requests a position by name. The two directions count as different questions.

* `Safe truth target t b` requires the tree to return the target for every transcript with at most `b` false answers. Equality of the answer and the truth consumes no budget. The editor never sees the remaining budget.
* `Within t n` bounds every branch, including early stops. `Fixed t qs` requires every branch to ask precisely the same list. `Fresh t []` prohibits repetition along every branch. These are independent conditions.
* `collect` asks a list of distinct questions, storing each answer in a table. `collect_safe` proves that the continuation needs to handle only tables whose discrepancies plus the remaining budget fit the initial budget.
* `adaptive_separation` follows the truthful path for one of two orders. If that order can tolerate one error and the other can tolerate `b` errors, their answers must differ at least `b+1` times in the first `n` slots of a tree bounded by `n+1`. In the last slot the editor can always be given the second order's truthful answer. The proof includes paths stopping before that slot.
* `fixed_separation` gives a stronger distance bound for a prescribed list. Its two truthful answer strings must differ more often than the sum of their error budgets.

### Translation desk

[Majority.lean](Referee/Majority.lean) uses the XOR representation checked in [Byline](Referee/Byline.lean). `directions` identifies both query types under the same shift. For at least two bits, `three_questions` exhibits a fixed, repetition-free tree using the first three positions. Each answer XOR its position proposes a shift. At least two proposals agree on the true shift, which determines the entire output. `lower` allows later questions to depend on the earlier replies and proves that two questions never suffice.

### Permutation desk

[PermutationDesk.lean](Referee/PermutationDesk.lean) represents a possible byline by two functions with both inverse laws. The identity byline and a transposition of indices `i,j` disagree on a question exactly when its index is `i` or `j`, independently of the direction. `swap_dist` computes the discrepancy count. `cover_two` and `cover_three` convert constraints on every pair to lower bounds for the number of questions. The proofs split off one index of small count, if one exists, and count the required questions at all remaining indices.

* `adaptive_lower` applies the two-per-pair condition to the truthful identity path before the last slot. Its length is at least `k`, hence the total budget is at least `k+1`.
* `fixed_lower` applies the three-per-pair condition to the whole prescribed list. It needs at least `2k−1` questions.

Both lower bounds allow repetition. The corresponding upper bounds use distinct questions. `optimal_adaptive` and `optimal_fixed` in [Appointment.lean](Referee/Appointment.lean) give exact budget equivalences for all `k ≥ 2`.

[Correction.lean](Referee/Correction.lean) gives an executable adaptive tree. Ask every position for its name. If all answers are correct, `clean` excludes a duplicate and the tree stops. Otherwise fix the incorrect position `i` and let `v` be the reported list. The true position of `v(i)` differs from `i` and truthfully reports that same name. Any duplicate must involve `i`, and only its true name can be missing. `Corrupted.repeated` and `Corrupted.missing` prove that the two searches find those names. The only error is already spent. `Corrupted.resolved` asks the duplicated name where it belongs and puts the missing name in its other occurrence.

[Appointment.lean](Referee/Appointment.lean) also gives a direct fixed-list decoder. Ask all positions, then ask all but one name for its position. The omitted name is arbitrary. A correct forward list suffices on its own, including when a reverse answer is false. If a forward answer was false, every reverse answer is true. Normally the decoder looks up the duplicated name's position. If that name was omitted, the missing name was necessarily queried. Its answer identifies the one entry to replace. `fixed_decode` proves both branches.

### Where the no-repeat guarantee ends

[TwoCorrections.lean](Referee/TwoCorrections.lean) adds a limitation for larger error budgets. `support_separation` applies to any adaptive tree without repeats. If a finite list covers all remaining questions distinguishing two possible truths, its length must exceed the sum of the two tolerable error budgets. An adversary can otherwise answer each distinguishing question according to one truth, spending one unit from the other budget. The question is removed from the list, so no future branch can reuse it.

For a transposition of two names there are only four distinguishing questions. `four_questions` and `two_impossible` show that even two errors cannot be corrected at this desk without repetitions. This holds for any tree, with no externally specified depth cap. It does not impose a two-error limitation on the translation desk.

### Executable checks

[QuestionRuns.lean](Referee/QuestionRuns.lean) interprets a tree against a list of answers. It returns the ordered questions and the decoded result when the answer list has exactly the length of that branch. `run_correct` links a successful run to `Safe` under the stated discrepancy budget.

All four kernel examples recover the zero-based byline `[2,0,3,1]`.

| Theorem | Replies | What is tested |
| --- | --- | --- |
| `sample_clean` | `[2,0,3,1]` | The adaptive tree stops after four questions. |
| `sample_duplicate` | `[2,1,3,1,3]` | Only name 1 is asked for its position, which is 3. |
| `sample_omitted` | `[2,1,3,1,1,0,2]` | Name 1 was omitted, so the correct reverse answer from name 0 locates the error. |
| `sample_reverse_error` | `[2,0,3,1,2,0,2]` | A false reverse reply leaves a correct forward list intact. |

`Audit.lean` checks the interpreter and three decoder definitions in addition to the theorem dependency audit. `verify.sh` runs the build, audit, highlights and fresh kernel replay.

## Appendix C.1, repeated questions

[Recount proof map](RECOUNT.md) covers the arbitrary-error extension. `Referee.Staircase.optimal` proves the adaptive and fixed optima at the permutation desk. The four lower and upper statements in `Referee.Translations` prove the corresponding XOR results. Both adaptive lower bounds hold for each underlying order. Both upper bounds use a single tree across every actual error count up to the tolerance. See [Highlights.lean](Highlights.lean) for the types.

For intermediate menus, Lean checks the disjoint-clique lower bound, both fixed amplification schedules, repetition of arbitrary noiseless adaptive trees and the sharper adaptive construction given a determining list of positions. The general adaptive argument for large menus known only to have a noiseless adaptive tree remains in the manuscript. No new theorem about constructing journals or their public data is assumed by the query proofs.

## Appendix C.3, the complete record

[Counting proofs](AMBIGUITY.md) details the list-size formulas and the interfaces. The editor asks all `2k` questions with no repetitions. `Referee.Ambiguity.Exact` certifies the existence of a duplicate-free list of exactly the claimed length with membership equivalent to the candidate condition. The relevant orders and the distance on answer strings use the same semantics as the adaptive questioning results.

* `clean_list`, `even_list`, `odd_list`, `zero_list` and `one_list` count the survivors for an undamaged record and every single typo.
* `journal` and `changed_lists` prove the four figure counts and the exact sizes of the restored and withdrawn sets. `possible_reply` identifies the answers still possible to each question in the affected direction under a four-error allowance.
* `conflict_list` and `crossover` compare the two odd-budget candidates in the manuscript by counting orders accepted by exactly one of them.

The global extremum among all possible records, the exclusion of other records over the stated finite ranges and the growing-team asymptotics remain outside these proofs.

## Appendices D.2–D.5, checking the registrar’s replies

All three modules use the namespace `Referee.Registrar`. Labels follow the first submitted form. The second form reports positions according to the inverse of a supplied permutation b. The true byline w is an arbitrary permutation. The registrar always reports truthfully.

### Reading the record

[Registrar](Referee/Registrar.lean) uses the same `Query`, `Order`, `truth`, `Candidate` and complete two-direction record as the previous counting results. For each audited edge, its position goes into P and its name into Q. A repeated edge adds nothing to either set. R contains the labels outside both. In Lean these sets are `Checked`, `Reserved` and `Spare`.

- `consistent_iff` proves that matching all registrar replies is equivalent to respecting all verified edges. `complete` extends an additional matching on free endpoints to an actual permutation.
- `points_errors` identifies the point count with the complement of the full-record error count. A verified edge can earn zero, one or two points.
- `lower` proves that to refute a promise of at least h correct replies on k names, t inspections must satisfy k < h + 2t. `journal` specializes to three promised replies on 1,024 names. `no_early_rejection` proves that a byline with at most 2,045 wrong replies can reproduce the complete transcript and terminal output of any deterministic tree of depth at most 510 on any true order.

### The largest number of correct replies still possible

[AnyBudget](Referee/AnyBudget.lean) defines a mark by finite backward propagation from P minus Q, following the second permutation backwards through R. X consists of the labels in Q minus P whose successors are marked. Equivalently, delete the R labels within each cycle of b and count the transitions from Q minus P to P minus Q. Labels in the intersection remain in place and break such runs.

The maximum over completions is the number of points already earned on verified edges, plus the size of R, plus the number of fixed points of b in R, plus the size of X. The formula allows any budget, repeated queries and multiple disagreement cycles.

- `ceiling_upper` charges each additional matching edge to a spare label or a start in X and bounds the double credits separately.
- `ceiling_attained` constructs an attaining partial assignment using the second form on X and on marked spare labels, and the first form on other spare labels. `complete` supplies a full byline.
- `refutes_iff` characterizes precisely which lower bounds on the number of correct answers have been disproved. `attainable_iff` gives the equivalent statement in terms of the original error allowance.
- `certificate` treats k = 2t + d and a promise of d + 1. Refutation is equivalent to t distinct verified edges, no verified edge scoring, all fixed points covered and the existence of an invariant subset containing P and disjoint from Q. This last condition says that no cycle of b meets both P and Q. `one_cycle` deduces that for a single nontrivial cycle, only agreeing positions were checked or only agreeing names were checked. This describes the verified edges even when the questions mixed the two directions.

### A sharp example

[CertifiedAudit](Referee/CertifiedAudit.lean) uses zero-based labels on 2t + 2 names for t at least three. The two forms differ by a cyclic shift on labels t through 2t − 1. The true order sends i to i + t + 2 modulo 2t + 2. The registrar checks the first t positions.

- `sole_cycle` verifies the single-cycle property by induction. `none_right` and `no_correct_reply` prove that every original answer in either direction is false.
- `sharp` verifies the refutation for every such t. `journal_sharp` supplies the 1,024-name example with 511 questions in the same candidate semantics used by `journal`.

The maximum-score formula is a theorem about finite permutations. Lean uses classical reasoning for the existence of a completion. The implementation cost, number of successful inspection sets, randomized strategies and their worst-case probabilities remain outside this formalization.

## Review and correspondence

- [Correspondence](Referee/Correspondence.lean) links the first decisive code to the interpretation of the diagonal sentence, the opposite byline and both scores. `first_report` works on any family with no consistency premise. For a single scanner, `appeal` uses the trace and diagonal implications to exhibit an opposing proof at a strictly later index. These are statements in Lean about the mechanism. The formalized derivability conditions, the primitive recursive proof printer and the second incompleteness argument for ZFC remain on paper.
- [ReplyAll](Referee/ReplyAll.lean) takes one row per pair listing the first r deliveries in decreasing order. It assumes r positive, vB rows and at most Bj deliveries through slot j for every j below rv. The proof of `reply_all` derives twice the sum of completion times at least r(v+1) times the number of rows. Equality forces packed rows, saturated prefixes and no delivery after rv. Passing from recipient lists to these data, extracting the plane, randomizing the order, and the packing gap are written arguments. `order_twelve` checks numerical identities only.
- [Receipts](Referee/Receipts.lean) establishes exchange symmetry at every finite horizon and for a reader of the entire stream. The policy chooses its next list from all previous joint answers, with coins fixed. The kernel also checks all 21 pairs occur once per coordinate for the five displayed planes. `five_rounds` evaluates the decoder on the printed and corrected receipts. The general distance formula uses a written proof and [finite certificates](../../preprints/whos-on-first/ReplyAll.py).
