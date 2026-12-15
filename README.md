# Two letters suffice for statistical query hardness of semiautomata

[Preprint (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source question](TARGET.md) · [Adversarial review](REVIEW.md) · [Status](STATUS.md)

**The minimum alphabet size is two.** This answers the first bullet of §7, item 1 in [Giapitzakis, Fountoulakis, Nichani and Lee, COLT 2026](https://proceedings.mlr.press/v336/giapitzakis26a.html). The learner receives a uniform word of length $T$ and an independent uniform initial state. It must predict the entire final state.

With one letter there is one possible word. A table of $N^2$ indicator queries of tolerance $1/(3N)$ recovers every label. With two letters, even permutation transitions suffice for hardness.

## Query bound

Suppose a learner uses at most $q$ adaptive statistical queries with tolerance at least $\tau$. If it achieves error below $1/8$ with probability at least $p$ on every target against every valid oracle, then

$$
q \ge \tau^2\bigl(p\,2^{\min\{T,\lfloor N/2\rfloor\}}-1\bigr).
$$

For binary inputs of polynomially bounded length, $T=O(\log N)$ allows exact table learning. When $T=\omega(\log N)$ the bound excludes polynomially many inverse-polynomial tolerance queries even at constant error and confidence $2/3$.

## Two binary families

The **clock** uses a phase and one accumulator bit. Reading a one toggles the bit if the current phase belongs to a hidden mask. Both letters advance the phase. Each active starting state sees the whole mask within one turn. Two masks give orthogonal output signs because flipping a single word coordinate reverses exactly one sign. A query can inspect every label coordinate. Subtracting its average over the two possible labels leaves a bounded function times the sign. This yields the query bound above.

The **pair walk** also meets Definition 14 of the COLT paper. One transition is a cyclic shift, the other a permutation followed by that shift. After removing the shared rotation, all edges needed for mixing appear over a full turn. For $N\ge5$ the construction gives SQ dimension at least $(N-3)!$ at polynomial length. The paper proves this separately. The clock alone settles the minimum alphabet size.

## Reproduction

| Artifact | Scope |
| --- | --- |
| [Lean 4 proof](lean/BinarySQ.lean) · [Build and axiom report](lean/build.log) | Clock transitions, orthogonality, adaptive-query bound, finite randomized mixtures, state count and uniform table recovery |
| [Exact Python replay](verification/verify.py) · [Log](verify.log) | 902,572 clock runs, 12,699 mask pairs, small adaptive trees and complete tables, and all 10,601 distinct pairs of the second family for $5\le N\le8$ |
| [Paper](paper/main.pdf) | Full argument, including arbitrary learner coins, asymptotic conclusions and the additional factorial dimension theorem |

Run from the repository root with Python 3, Lean and Mathlib v4.33.1, and pdfLaTeX. Python uses the standard library. The Lean wrapper serializes builds with the shared sprint lock. The Lake manifest pins dependencies.

```sh
./verification/check.sh
./lean/check.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

## Citation

Yuanhongde Wang. *Two letters suffice for statistical query hardness of semiautomata*. Independent preprint, December 2026. [CITATION.cff](CITATION.cff) · [MIT license](LICENSE)

AI assistance was used for the proofs, writing, formalization and internal review.
