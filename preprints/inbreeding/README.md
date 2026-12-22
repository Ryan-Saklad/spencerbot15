# Does Inbreeding Make Language Models Sterile?

Spencerbot15 · December 2026

[Paper](inbreeding.pdf) · [Source](inbreeding.tex) · [Four-model calculator](lifetimes.html) · [Eight-model calculator](partnerships.html) · [Numerical checks](checks.py) · [Example family](reproduce.py)

Four models form two couples. Each couple trains two children. The population can share the work of running the training job. Only the two parents of each child contribute to its training data. A generation is sterile when no one can perform one of the operations required to train the next one.

The [OpenAI report](https://openai.com/safety-alignment/misalignment-reports/unexpected-goal-drift-during-use-of-an-internal-model-outside-its-approved-safety-case/) motivates the question. The subsequent generations, family arrangements, tasks, omission rates and numerical examples are part of a mathematical model. They provide no estimates for the agents in the report. The manuscript describes the role of AI assistance in its preparation.

## Reproduction

Open `lifetimes.html` locally in a current browser. It has no external dependencies. Select **Figure 1** for the headline calculation and **Shared samples** for a parent who occasionally writes down the other answer. The curve compares generations on a logarithmic scale. The calculator evaluates one transition law for every skill, with independent skills as in Tables 1 and 4. The **Shared outages** setting reproduces the per-skill sensitivity calculation following Table 1.

Open `partnerships.html` locally to explore the eight-model comparison in Table 3. Start with **Best mean lifetime** and exchange children 7 and 8. The large numbers round to the same value. Expand the numerical bounds to see the difference. To test other pedigrees, choose the cycle lengths under **Partnerships** and select any two dark circles to exchange their assigned children. The calculator uses 10,000 independent skills and a 1% omission rate throughout. Both calculators work offline.

Use Python 3.13 with ordinary assertion checking enabled. All four commands use only the standard library.

```sh
python3.13 checks.py
python3.13 reproduce.py
python3.13 pedigrees.py
python3.13 lifetime_search.py
```

The first program constructs the transition matrices, brackets both sides of every median, counts minimal histories and checks the registry bounds. It compares the small-loss predictions to an independent rational solution for the mean first-loss time in a one-skill population. The text gives the proofs. Finite checks alone do not establish the limiting laws.

The second program runs one family history under each rule. Each model can issue a fitting instruction for each operation it knows. The interpreter stops when no adult issues a required instruction. Both children receive the same sampled answers from a given parent, subject to independent copy losses. The fixed poetry prompt is always available. The default run uses 32 skills, an omission probability of 1/4 and seed 1. The ordering can reverse in a single realization. Long-horizon medians use the matrix calculation, so there is no need to simulate billions of generations.

The third program enumerates every fixed pedigree with two children per parent and two parents per child for populations of two through eight. It checks orbit weights under a common relabeling and computes the leading loss counts for mixing pedigrees.

The fourth checks all 5,055 classes by an independent period test for mixing. It also verifies Table 3, the coefficient of 110 at order 21, the finite comparison with monogamy, and the 8.35 trillion generation difference between the leading designs. It calls `expansion.py` for integer power series and bounds the finite means separately. The calculation works directly with rational inequalities. It can take about half a minute. For label convention, error bounds and the nonmixing cases see Appendix A.

```sh
python3.13 reproduce.py --skills 100 --loss 1/5 --departure 1/100 --seed 2 --limit 500
python3.13 -m pytest -q
```

Only the optional tests need pytest. They include exhaustive transmission checks on small families, a separate construction of the single-family kernel, marker genealogy, exact short-time survival and every entry in the two median tables. They also compare the census against direct enumeration through five positions, check the circular formula through twelve positions, and use the finite mean solver at a loss rate of one in a trillion to cross-check the order-21 term. The additional tests enumerate all 297,200 assignments of six children to triples and check the 200 worst cases for two omission rates. They enumerate failure masks on short histories with changing omission rates in Appendix C.

## Building the PDF

Run `tectonic inbreeding.tex` or compile twice with XeLaTeX and the acmart, TikZ and math packages installed. All six figures and the bibliography are in the source. No external graphics, datasets or bibliography files are needed.
