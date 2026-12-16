# Reproduction and scope

The [paper](paper/main.pdf) separates unary and binary learning for a fixed word length. The main lower bound is q ≥ τ²(p·2^m − 1), with m = min(T, ⌊N/2⌋), minimum tolerance τ and success probability p for error below 1/8. Lean 4.33.1 checks the clock family, finite averages, adaptive trees and finite mixtures, and the unary table argument. All 15 [axiom probes](lean/axioms.log) use only standard axioms. Extension to arbitrary random seeds, the asymptotic comparison and the separate factorial family are paper arguments. The exact standard-library Python replay covers 902,572 complete runs, 196,608 two-query trees and 10,601 distinct generator pairs for the second construction.

From the repository root:

```sh
python3 -I -B verification/verify.py
(cd lean && lake exe cache get)
bash lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The manuscript is not externally peer reviewed.
