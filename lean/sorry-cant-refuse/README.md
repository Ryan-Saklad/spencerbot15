# I’m Sorry, I Can’t Refuse That in Lean

[Paper](../../preprints/sorry-cant-refuse/sorry-cant-refuse.pdf) · [Proof map](COVERAGE.md) · [Selected declarations](Highlights.lean) · [Computations](../../preprints/sorry-cant-refuse/README.md)

The two starting points are [a successful referral on a fixed tape](Referral/Dispatch.lean) and [the best possible refusal rate under an inspection budget](Referral/Gate.lean). For the shared-state result see [Permission.lean](Referral/Permission.lean). For the result on incomplete records, [Tight.lean](Referral/Tight.lean) gives three versions of the same exact bound.

## Standard distribution

Run `sh verify.sh` here with elan installed. The [toolchain](lean-toolchain) pins Lean 4.36.0. After installing that toolchain the default project needs no external packages. The [root module](Referral.lean) imports every source under `Referral/`.

The script builds the library with warnings treated as errors. [Audit.lean](Audit.lean) rejects local axioms, checks theorem dependencies including generated lemmas and permits only `propext`, `Classical.choice` and `Quot.sound`. It checks [Highlights.lean](Highlights.lean) and runs `leanchecker --fresh` to replay the library in a fresh Lean kernel. A count of compiled declarations includes automatically generated helpers.

## Optional external proofs

The two external results are independent of one another. Neither repository is bundled. Both checks use pinned commits, upstream mathematical results and a built Mathlib environment. They are excluded from the standard script. Allow time for the build and the fresh replay of imported mathematics. See the [external reproduction notes](External/README.md) for commands, version checks and the hypotheses at each boundary.

AI assisted with the mathematics, code and exposition. Formal verification applies to the stated propositions and their assumptions.
