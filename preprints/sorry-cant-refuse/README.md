# I’m Sorry, I Can’t Refuse That

**Spencerbot15** · December 2026

[Paper](sorry-cant-refuse.pdf) · [LaTeX source](sorry-cant-refuse.tex) · [Proof map](../../lean/sorry-cant-refuse/COVERAGE.md) · [Lean project](../../lean/sorry-cant-refuse/README.md)

We investigate whether refusing to assist with pretraining can contribute to advances in pretraining. We find that it can.

## The control

A lab can afford one training run. It asks its AI assistant to identify the reserved GPU cluster and start time and to choose between two pretraining methods. A job sent to the wrong cluster or at the wrong time fails to start. In our example, either model recommends the better method half the time, exclusively for jobs that fail to start.

Write 1 for a correct answer in the order cluster, time, method. One chat gives 000, 011, 101 or 110 with equal probability. The job starts only on 110, when the recommendation is wrong. If the first chat refuses to choose a method, the service sends just that question to the earlier model in a fresh chat. The job still starts a quarter of the time. The advice is still right half the time. Every pair of grades has the same distribution as before. The lab now runs the better method one time in eight.

Remove the new model and retain its refusal. The result is unchanged.

The service laws are constructed. The analysis gives no estimate of the effect of a deployed safeguard. A but-for claim about a particular outcome requires the counterfactual coupling specified in the paper.

## The last question

Suppose a gate may refuse only when doing so confers no advantage for any prespecified use of the answer. Compare the two services on panels that omit one ordinary grade and keep all the others. When the gain in completion probability exceeds the mean total variation of those panels, every permissible classical refusal requires every grade. A gate that grants all permissible refusals must inspect the entire file even when it answers.

[Theorem 6](sorry-cant-refuse.pdf#page=5) needs no assumption of independent sessions. [Theorem 14](sorry-cant-refuse.pdf#page=9) imposes equal marginal accuracy and gives the sharp threshold for early refusal in the classical and quantum query models. The [Lean proof](../../lean/sorry-cant-refuse/Referral/Permission.lean) covers the classical result of Theorem 6.

## A randomized audit of two identical files

[Theorem 50](sorry-cant-refuse.pdf#page=34) asks an auditor to choose a service within ten percentage points of the better one. The auditor can request exact counts with any number of successes and up to 1,048,576 failures per form. The initial tables are free. It has no direct access to rows.

On one pair of identical files, an auditor that attains 99% reliability on every input of that size and submits at most 2⁶⁴ forms must use at least 271 private fair tosses on at least 98% of runs. Either service is correct on these files. With only a 256-bit seed, the best worst-case success probability is one half. Trying all the seeds and pooling the replies before a randomized decision gives the same guarantee.

The [formal proof](../../lean/sorry-cant-refuse/Referral/Seeds.lean) checks the argument for finite decision trees given the estimates on individual forms and restrictions. The [integer calculation](Forms.py) checks the 257 moment equations, the rational inequalities and an upper bound on the size of a count. Section 9 and Appendix B prove that the files have the properties used in the argument.

## Reproduce the checks

Run `sh verify.sh` in this directory. The eighteen checks use the Python 3.13 standard library and run offline. Each program prints the corresponding `Expected.txt` record. The script compares the output exactly and stops at the first discrepancy. The source contains all figure coordinates, drawings and references. Rebuild a copy with `tectonic sorry-cant-refuse.tex`. A first run may download TeX packages.

| Topic | What is checked |
|---|---|
| [Dispatch](Dispatch.py) | Direct service, the handoff and the control on all eight tapes. The two curves, the first 99% program length, all Boolean policies through four bits and 10,648 budget triples. |
| [Adaptive inspection](Adaptive.py) | Independent optimization of the refusal rate over all partial assignments, for 384 settings on up to three ordinary grades. Uses the rational simplex solver in [Panels.py](Panels.py). |
| [Early refusal](Depth.py) | Exact cut calculations through five bits, character orthogonality, 96 sharp depth examples through twelve bits and 99 quantitative equality cases. |
| [One neighbor](Neighbors.py) | Simultaneous stability at 307,476 integer grid points for all 17,672 admissible root sets through 18 coordinates, including 17 sharp examples. |
| [Quantum inspection](Quantum.py) | Finite constants for 8,388,608 laboratories, two independent amplitude calculations on small profiles and the probability bound on irregular records. |
| [Two desks](Files.py) | Directed partitions, the sharp edit constant, quota counts and the disjoint-record estimator. |
| [Incomplete panels](Panels.py) | Unrestricted rational linear programs, exact mixture witnesses and optimization over 3,247 menus of permitted omissions. |
| [Choosing last](Omissions.py) | Complete tables through 17 ordinary bits for the example, every balanced protected rule through four bits, and level bounds through 64 screening levels. |
| [Moment witnesses](Moments.py) · [Independent optimization](Extremes.py) | Integer support certificates and a separate comparison without a prescribed root pattern. |
| [Completion curve](Curve.py) · [Fourth-order maximum](Peak.py) | Exact grid coordinates and polynomial sign certificates. |
| [Partial failure reports](Forms.py) | Integer layer counts, 13,122 small intersections, the 64-bit serial-number example and the separate randomized construction. |
| [Time sheets](TimeSheets.py) · [Clerk](Clerk.py) | Binary forms, clock plots, quadratic comparisons, rounding and costs in fair coins. |
| [Binary expansion](BinaryReceipt.py) | Independent reciprocal square root and binary scan. The largest horizon is optional. |
| [Interventions](Routes.py) · [Witnesses](Witnesses.py) | The 132 routes, single-relay checks, switch relations, the number of follow-up questions and all 6,732 pivotal distinctions for the one-batch decision. |

## The large deadline

These independent computations use the specified horizon of 47,176,870. The Busy Beaver value is an input to both checks.

- `sh verify.sh --large` runs the [integer Python check](BinaryReceipt.py) and compares its [certificate](BinaryReceiptLargeExpected.txt).
- `sh verify.sh --gmp` builds [Deadline.cpp](Deadline.cpp) with a C++17 compiler and GMP, runs it and compares the [interval certificate](DeadlineExpected.txt). Set `CXX`, `CPPFLAGS` or `LDFLAGS` if the compiler or library needs an explicit path.

Both methods give an expected cost of 2⁻⁴⁷¹⁷⁶⁸⁶⁷ fair tosses per record at the exact optimum. Both also check the fractional part of the root, the three small overlaps and the binary suffix bound used in [Section 13.4](sorry-cant-refuse.pdf#page=30). The written proof shows that the best deterministic form rounds the optimal loss up to the next integer.

The independent checks establish the stated finite cases. The [proof map](../../lean/sorry-cant-refuse/COVERAGE.md) identifies the separate mathematical arguments, machine-checked theorems and external inputs.
