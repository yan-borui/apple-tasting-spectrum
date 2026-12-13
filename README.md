# A Continuum of Mistake Bounds for Deterministic Apple Tasting

[Borui Yan](https://github.com/yan-borui) · Preprint · 13 December 2026

[Read the paper](paper/paper.pdf) · [Download v1.0.0](https://github.com/yan-borui/apple-tasting-spectrum/releases/tag/v1.0.0) · [Explore the Lean proofs](lean/README.md)

In apple tasting, a learner sees the true label only when it predicts one. Can a single fixed class have a deterministic mistake bound strictly between $\sqrt T$ and $\sqrt{T\log T}$?

The paper constructs a continuum of such rates, including $\Theta(\sqrt{T\log\log T})$. For every eventually nondecreasing $g$ satisfying $1\le g(T)\le C\log T$ and $g(T^2)\le Cg(T)$ for all sufficiently large $T$, one fixed countable class attains the optimal deterministic rate $\Theta(\sqrt{Tg(T)})$ at every sufficiently large horizon. These classes all have Littlestone dimension two and randomized rate $\Theta(\sqrt T)$.

## Build the paper

Run `latexmk -pdf main.tex` in [paper](paper/) with pdfLaTeX and BibTeX installed. The [main source](paper/main.tex) includes the AI disclosure and a guide to the formal results in Appendix B.

## Check the proofs

With Git and Elan installed, run these commands in [lean](lean/).

```sh
lake exe cache get
lake build Research
```

The project uses Lean 4.36.0 and pins Mathlib in its manifest. It formalizes the deterministic rate construction, the local upper bound, counting inequalities and a large-capacity case of the lower bound. The dimension, randomization, oscillation and finite-expert results have proofs in the paper. The [proof guide](lean/README.md) details the scope of each module.

The [entry point](lean/Research.lean) prints the axiom dependencies of 17 declarations. The [recorded output](verification/axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound`.
