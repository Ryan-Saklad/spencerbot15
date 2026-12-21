# Reproducing the two external proofs

[Proof map](../COVERAGE.md) · [Standard project](../README.md)

These are independent optional checks with Lean 4.36.0. Use clean, dedicated checkouts at the linked commits. Both scripts compare the local declarations with recorded axiom output and finish with fresh kernel replay. Replay can cost considerably more than compilation of the local modules.

## A fixed clock in first-order ZF

Run from the parent directory containing `Referral.lean`. Supply a checkout of [James Chang’s OpenTuring project](https://github.com/jamesyc/OpenTuring/tree/a7c69d95ed063587a2d5d934a70c5a40b7faa0a6). Python 3.13 and that checkout's pinned Lean dependencies are required.

```sh
sh External/verify.sh /path/to/OpenTuring
```

[The script](verify.sh) checks the commit and source tree, builds the local clock, runs the upstream generator and builds the specified targets in `ZF155/formalization`. It writes build products in the checkouts. It checks the upstream axiom report, compiles [ZFReceipt.lean](ZFReceipt.lean) and compares the result with [Expected.txt](Expected.txt).

`Referral.ZFReceipt.receipt` imports the 155-state result. It identifies a closed first-order sentence with strict improvement in an eight-row slice in each membership structure. In the standard hierarchy it identifies that sentence with a positive difference at some finite cutoff of the literal runner. It reports no such cutoff and no proof of either polarity in the specified ZF calculus. The semantic and syntactic statements use different definitions. An internal history need not have standard length.

## A missing grade in a quantum query process

Supply the [determinant proof repository](https://github.com/physical-superintelligence/aaronson-ambainis/tree/2a6ceaef872ae993708950f951989134084b851a) and a built project using [Mathlib at the selected revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). A built Mathlib checkout itself also works as the second path. The formalization directory above provides the environment used for this replay.

```sh
sh External/Influence/verify.sh /path/to/aaronson-ambainis /path/to/OpenTuring/ZF155/formalization
```

[The script](Influence/verify.sh) reads the [sixteen modules](Influence/modules) of the determinant proof directly from the pinned commit. For compatibility with the later field notation for polynomial coefficients, it rewrites five lines across `DetLow/Unit` and `DetBij/Perm` in a build copy. It leaves the source repository intact. The local [audit](Influence/Audit.lean) and [expected record](Influence/Expected.txt) cover the imported determinant modules and the local argument.

[Layers](Influence/Layers.lean), [Faces](Influence/Faces.lean), [Pairs](Influence/Pairs.lean) and [Bracket](Influence/Bracket.lean) derive a two-sided estimate from the determinant inequality. [Oracles](Influence/Oracles.lean), [Forward](Influence/Forward.lean) and [Rows](Influence/Rows.lean) handle the query hybrid and truncated test. [Stopping](Influence/Stopping.lean) links them. In particular `RefusalAA.Process.a_panel` gives the coordinate inequality with constant 25,000.

A `Process` supplies a family of truncated trials in a real inner-product space. The trials use a specified phase action, one eventual output law, monotone stopping records, compatible live masses and a summable tail. The theorem is conditional on that representation. The physical reduction and the matching constructive protocol have written proofs.
