# Two letters suffice for statistical query hardness of semiautomata

The minimum alphabet size for statistical query hardness is two, even for permutations with a uniform observed initial state and the entire final state as the label. A binary parity clock gives an exponential query lower bound, whereas the unary case permits exact table recovery.

**Problem source:** [COLT 2026 · George Giapitzakis, Kimon Fountoulakis, Eshaan Nichani and Jason D. Lee, §7, p. 12, minimal alphabet size](https://raw.githubusercontent.com/mlresearch/v336/main/assets/giapitzakis26a/giapitzakis26a.pdf#page=12). This answers the minimal-alphabet question in the uniform model of Definitions 2–3 and §4. A separate construction gives factorial statistical query dimension for polynomial word lengths. The paper does not claim an optimal mixing length or a lower bound for learners using raw examples.

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/BinarySQ.lean) · [Verification scope](STATUS.md)

By Yuanhongde Wang ([ORCID](https://orcid.org/0009-0002-0915-1481)). AI tools assisted research, writing and verification.
