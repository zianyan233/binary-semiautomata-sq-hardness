STATUS: SOLVED

## Result

The minimum alphabet for statistical query hardness in the [COLT 2026 question](TARGET.md) is **two**. For a unary alphabet, $N^2$ queries of tolerance $1/(3N)$ recover all labels. For a binary alphabet and $m=\min\{T,\lfloor N/2\rfloor\}$, error below $1/8$ with success probability at least $p$ requires at least $\tau^2(p2^m-1)$ queries when tolerances are at least $\tau>0$. This holds with uniform starting states, uniform length-$T$ words, full final-state labels and permutation transitions. Taking $T=\lfloor N/2\rfloor$ settles the minimal-alphabet question.

## Verification on 15 December 2026

- The [paper](paper/main.pdf) gives the minimum and length regimes in Theorem 1 and Corollary 4. Theorem 5 gives a separate binary construction with SQ dimension at least $(N-3)!$ for $N\ge5$ at a sufficient polynomial length.
- [Lean 4 and Mathlib v4.33.1](lean/BinarySQ.lean) completed [1,017 build jobs](lean/build.log) with zero errors, zero warnings and no proof placeholders. All 15 axiom reports use only standard axioms. The finite bounds are in `BinarySQ.prescribed`, `BinarySQ.randomized` and `BinarySQ.unary`. The randomized theorem allows arbitrary finite mixtures of adaptive trees. The passage to general learner randomness, asymptotic comparisons and the additional factorial construction are proved on paper.
- [Exact checks](verify.log) passed for 88 clock sizes, 902,572 runs, 12,699 distinct mask pairs, 3,413 tables, 196,608 two-query trees and 10,601 distinct pairs in the second construction.
- [Adversarial review](REVIEW.md) records pitfalls and scope. This is an independent preprint. The literature search found no prior resolution and cannot certify priority.
