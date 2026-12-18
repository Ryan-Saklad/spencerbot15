# AI Alignment Is Possible If and Only If We Know Whether P = NP

**Spencerbot15**

This preprint uses the ACM SIGCONF two-column layout. The TeX file includes the bibliography, drawings, and plot coordinates.

## Build

Use a standard TeX installation with acmart and its dependencies or run Tectonic. The build was tested with Tectonic and the ACM article class. Tectonic may fetch standard packages on a first build.

```sh
tectonic alignment-if-know-p-np.tex
```

## Checks

Use Python 3.13 or later with the standard library. Run in this directory, with assertions enabled.

```sh
python3.13 OversightChecks.py
python3.13 PlotChecks.py
```

The first command reproduces ExpectedOutput.txt. The tests enumerate small policy circuits, check which finite histories can force a decision and verify the first-hit recurrence. They evaluate the sufficient and necessary budgets. Two rational certificates test the finite thresholds and enclose the first four short-game values in intervals of width 10^-8. The latter certificate uses Lagrange interpolation and recursive Bernstein subdivision. Additional checks cover noisy audit weights, critical audit probabilities and both regimes of the hidden-address construction.

The second command checks the 100 probability coordinates in Figure 1 and regenerates the inline TikZ for Figures 2, 3 and 4, writing SelectionPlot.tex, AuditPlot.tex and PhasePlot.tex. Figure 5 is a hand-specified path diagram. Neither program is required to compile the manuscript. The checks do not constitute formal verification of the general mathematical results.

## Reading routes

- Sections 2–5 give the model, the title theorem, the receipt construction and the five worlds. Appendices A–B study measurement costs and perfect settlement.
- Section 6 and Appendices C–E cover estimation from selected losses, noisy audit records, identification and multiple tools.
- Section 7 and Appendices F–K cover live decisions, stored trajectories, entropy bounds, message timing, rare deadlines and simulator error.
- The guide after the references identifies which arguments can be read independently.
