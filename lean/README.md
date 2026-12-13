# A Continuum of Mistake Bounds for Deterministic Apple Tasting

## Reproduce the formal results

With Git and Elan installed, run the following in the directory containing `lakefile.toml`.

```text
lake exe cache get
lake build Research
```

The project uses Lean 4.36.0. The manifest pins Mathlib and its dependencies. Keep the local `.lake` directory for incremental builds. [Research.lean](Research.lean) imports the proofs and prints axiom dependencies for 17 declarations. The lists use only `propext`, `Classical.choice` and `Quot.sound`.

## Where to read the proofs

- [Defs](Research/Tasting/Defs.lean) specifies the observable history, plays and mistakes. [Arbitrary](Research/Tasting/Arbitrary.lean) proves the two error bounds in Theorem 4 for arbitrary sets of positive rows. It reduces a realized play to the target and finitely many witnesses for successful weight tests. [Rate](Research/Tasting/Rate.lean) derives the total bound for both finite and unrestricted columns.
- [Matrix](Research/Tasting/Matrix.lean), [Parameters](Research/Tasting/Parameters.lean) and [Lower](Research/Tasting/Lower.lean) give the finite construction, estimates and avoidance argument. [Glue](Research/Tasting/Glue.lean) assembles one fixed class. [Regularity](Research/Tasting/Regularity.lean) derives the deterministic part of Theorem 1 under the square condition by applying [Logarithmic](Research/Tasting/Logarithmic.lean). It also proves equivalence with the tenth-power condition for eventually nondecreasing functions.
- [Sharpness](Research/Tasting/Sharpness.lean) proves the block lower bound of Corollary 7 for $128\le\log D$, $D\le T$ and $T\ge8\cdot24^8$, with a class allowed to depend on $T,D$. [Capacity](Research/Tasting/Capacity.lean) proves the necessary rectangle and square counting inequalities for matrices with finite positive sets.

The formal block construction omits the repeated-pair restriction. The dimension and randomization results, oscillation, the finite-expert game, the other regimes in Corollary 7 and the fixed-class capacity comparison use paper proofs. The formal prediction rule uses a witness of at most $D$ rows and the false-positive constant 4. Appendix B specifies the correspondence.

OpenAI Codex assisted in writing the proofs.
