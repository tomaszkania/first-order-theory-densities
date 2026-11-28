# Asymptotic densities of first-order theories

**Tomasz Kania and Marek Zaionc** · [Paper (PDF)](paper/First_order_theory_densities.pdf) · [LaTeX](paper/First_order_theory_densities.tex) · [Paper-to-Lean correspondence](docs/formalisation.md)

What proportion of first-order sentences of size *n* have a proof in a given theory? In the unary De Bruijn syntax studied in the paper, this proportion has a limit for every theory. A proper deductive extension strictly increases that limit. For computably enumerable theories, the paper proves that the limiting density and the theorem set have the same Turing degree.

For the basis consisting of negation, conjunction and disjunction, the paper also bounds the fraction of ZFC theorems already provable in ZF. Assuming ZFC is consistent, this fraction exceeds **0.76097779424339739355**. Lean independently checks the threshold **0.76097779** from the unlabelled counting estimates; the additional decimal places come from outward-rounded Python interval arithmetic. The true ZF/ZFC ratio is unknown.

## Check the Lean development

Install [elan](https://lean-lang.org/install/), then run these commands in the repository root:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The toolchain is Lean 4.23.0, and the Lake manifest pins the mathlib revision. [Density.lean](Density.lean) imports the proof modules. [Audit.lean](Audit.lean) rejects additional foundational axioms and proof placeholders. Classical choice in Lean's metatheory does not add the axiom of choice to the object theory called ZF.

The [correspondence document](docs/formalisation.md) identifies the actual Lean statements and their hypotheses, including where the proofs use external mathematics. In particular, the project does not formalise singularity transfer, Cohen's independence theorem or the large-cardinal model constructions.

## Reproduce the numerical bounds

Python 3.10 or later suffices, with no third-party packages:

```sh
python3 scripts/theorem_density_ratio_bounds.py --saturation
python3 scripts/check_classifier.py
```

The first command reproduces the [reference output](expected/numerical_bounds.txt), including the enclosure for unlimited classifier budgets. The second enumerates formula trees through size 11 and compares the two label counts in 228 size fibres. The [notebook](reproduce.ipynb) uses the same scripts without installing a package.

To typeset the paper, run `pdflatex First_order_theory_densities.tex` twice in [paper/](paper/) with a standard TeX Live installation. The [GitHub workflow](.github/workflows/check.yml) builds the proofs, audits their dependencies, runs both numerical checks and compiles the manuscript.

## Authors and citation

- **Tomasz Kania**: Mathematical Institute, Czech Academy of Sciences, Prague; Institute of Mathematics and Computer Science, Jagiellonian University, Kraków.
- **Marek Zaionc**: Department of Theoretical Computer Science, Faculty of Mathematics and Computer Science, Jagiellonian University, Kraków.

Citation metadata for [`tomaszkania/first-order-theory-densities`](https://github.com/tomaszkania/first-order-theory-densities) are provided in [CITATION.cff](CITATION.cff).

## Declaration on the use of AI

We used Astra 6.2 to help finalise the proofs of Theorems B and C, to formalise parts of the paper in Lean, and to check the Python script for the numerical bounds in Appendix B.
