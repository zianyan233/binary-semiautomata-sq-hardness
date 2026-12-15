# Adversarial review

This is an internal review of the [preprint](paper/main.pdf), including attempts to break the construction. It is not independent peer review.

## Does the problem allow parity?

The [COLT paper](https://proceedings.mlr.press/v336/giapitzakis26a.html) distinguishes its approach from the usual fixed-start DFA reduction in §2.2. Definitions 2–3 and §4 allow arbitrary transitions. Section 7 explicitly entertains transitions beyond transpositions. The question concerns worst-case learning of final states. It does not specify a proof method. Both families consist of time-homogeneous binary permutations with no accepting set. Sections 4–6 of the preprint give a second argument that also meets the global agreement criterion.

## Could the input or output leak the mask?

- **Uncontrolled starting state.** A DFA computing a parity from one initial state might become easy elsewhere. Here every active state sees all phases within the first $m$ letters. For two different masks and a given phase, the differing position can depend on that phase. Cancellation takes place conditionally, before averaging over starting states.
- **Repeated visits.** The same mask bit can occur many times at large $T$. The pairing flips one word coordinate. Later visits use independent coordinates and leave that flip uncompensated.
- **Full labels.** A query can inspect the copy, phase, accumulator, starting state and word jointly. The two candidate labels at each input are fixed independently of the target. Their half-difference handles every such statistic. On idle states the reference is exact.
- **Odd $N$ or $T$ much smaller than $N$.** A single short clock padded by many idle states would make a constant error lower bound invalid. Disjoint copies give $0\le r<2m\le2mc$, so more than half the support is active. When $m=1$ the phase stays fixed and the bit calculation still works.

## Can a learner evade the counting argument?

- **Full-label agreement is too large.** With no padding the clock has agreement $1/2$. Subtracting $1/N$ would not give the desired near orthogonality for large $N$. Lemma 3 bounds the sum of squared differences from an input-dependent two-label baseline. Theorem 1 never uses the source paper's Theorem 15.
- **Adaptivity.** Count masks at their first departure from the reference path. No bound on the later behavior of those masks is needed. The Lean proof uses a recursive version of this charge. A query may have tolerance larger than the common floor. Every reply within the floor is admissible.
- **Randomized strategies.** The oracle for a mask depends only on that mask, the statistic and the fixed tolerance floor. It works for every random seed. Only after these oracles have been fixed is the seed frozen to count successes. The finite sum over masks commutes with expectation.
- **Endpoint and improper predictions.** Pairwise distance at least $1/4$ excludes two errors strictly below $1/8$ for any one hypothesis. A request for error at most $1/10$ meets this strict requirement. There is no requirement to output a transition table.
- **Unary obstruction.** An arbitrarily large prescribed word length still leaves one unary word. Threshold queries recover all values on the support. The empty word, or a single state, is trivial. Positive-length inputs require a nonempty alphabet.
- **Growth rates.** The fixed binary alphabet and $T=\lfloor N/2\rfloor$ keep all problem parameters polynomial in $N$. The statement for $\omega(\log N)$ assumes polynomially bounded $T$. No uniform superpolynomial query claim in the combined parameters is made for arbitrarily large $T$.

## Does the pair walk really mix?

1. The two machines read the same letter. The two paths receive the same rotation and either both extra permutations or neither. Using independent letters would prove a different result.
2. The identity average in the rotating frame can have operator norm one on the zero-sum space at any single step. The proof uses the sum of squared movements over the full cycle. It never multiplies individual spectral gaps or assumes the factors commute.
3. The common odd exponent isolates a simultaneous adjacent swap. Those swaps generate the diagonal symmetric group, with precisely two orbits on ordered pairs. A point where the two permutations differ supplies a bridge. Powers certify connectivity alone. They are not simulated as prescribed random words.
4. The graph bound uses a simple path and counts each undirected edge at least once. Loops and duplicate edges cannot reduce the sum. Taking the square root of the squared-norm contraction introduces a factor two in the exponent. The initial norm times the norm of the diagonal indicator is $\sqrt{1-1/N}$.
5. At $N=5$ the family has just two members. Even there $1/N+1/d=7/10<3/4$, so the separation and distinctness claims hold. The construction gives factorial order in the logarithmic sense. It does not attain exactly $N!$ or establish sharp mixing time.

## Evidence and limits

The [exact replay](verify.log) is finite. The short test horizon 128 in the second family checks small instances only. The [Lean audit](lean/build.log) concerns the clock argument and the table test. The factorial dimension result uses the analytic proof in the paper. The [selection record](TARGET.md) documents the search for earlier answers. Search coverage cannot settle priority.

