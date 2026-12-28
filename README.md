# Uniform recovery from phaseless bits and dithered scalar measurements

GitHub user dIHlHIb

[Chen, Mazumdar and Yuan](https://arxiv.org/pdf/2607.06750#page=22) ask for lower bounds matching the cube-root error powers in two models. [Erol's first paper](https://doi.org/10.5281/zenodo.25399388) uses sparse support entropy. It also notes that its bound covers multi-bit quantizers with ±1 rows, counted by comparator levels, and that independent dithers give an exponentially small failure probability. The same author's later [symmetric collision theorem](https://doi.org/10.5281/zenodo.25410597) also implies the basic dithered grid obstruction in the ball by shrinking the two signals. We explain this implication in the [paper](paper.pdf).

Let 2 ≤ k ≤ n, 0 < r ≤ 1/32 and n ≥ k/r². Consider real unit vectors with ℓ₁ norm at most √k. Put M = k r⁻³ log(e n r²/k). With independent standard Gaussian rows, positive phaseless thresholds fixed in advance and fixed tie conventions, m ≤ cM rows give a collision with probability at least 1 − exp(−J/80), where c > 0 is an absolute constant and J is defined in the paper. That is, two such vectors x and y give identical data with min(‖x−y‖₂, ‖x+y‖₂) ≥ r/√2. For fixed rows of average Euclidean norm at most √n and a grid of step δ > 0 with independent offsets uniform over one period, the same probability bound holds over the offsets when m ≤ cδM, even with infinitely many bins. Theorem 1 also gives the dimension cutoff and a deterministic bound for fixed rows at a common positive phaseless threshold.

## Lean checks

Run `sh check.sh` with Lean 4.19.0 and Std for the proofs and three
negative tests. [Scope and theorem names](STATUS.md)

The finite proofs cover word balls, fibers, the integer form of the
entropy obstruction, integer second moments and cutoff arithmetic.
`Words.embeddedCollision` constructs coordinate vectors for the single
fixed base used in the random models. It proves unit norm, the ℓ₁
budget, identical observations and separation in both signs under the
low-information condition. It is parametric in elementary scalar laws
satisfied by the reals and takes explicit scale conditions.

`Words.collisionTail` proves the conditional probability step. Given
the one-row exponential moment bounds, their product budget, expectation
factorization and the stated integral laws, the probability of no such
collision is at most exp(−J/80). Theorem 1 is **not** proved in Lean. Lean does
not derive those moment bounds for Gaussians or dithers, the product
budget from the sample scales, or the fixed-design cap argument.
The additions are AI-generated with no human review.

## Reproduce the finite checks

Run from this directory with Python 3.8 or later and its standard library.

```sh
python3 -B check.py
```

Expect 2,560 volume comparisons, 237 projected word distributions (seven constant), 1,185 dither integrals over one period and 1,185 phaseless integrals over base projections in [-9, 9], not over the whole line. Each integral is bounded from above by splitting at every breakpoint in its range and rounding the exponential of entropy divided by four upwards to a multiple of 1/65,536 via exact integer comparisons. Ties are tested separately. These finite tests cover auxiliary inequalities in the [proof](paper.tex). They do not simulate asymptotic recovery or establish the continuous probability theorems.

## Limits

Real, nonadaptive measurements and worst-case error for a fixed realized design. The theorem assumes n ≥ 6, 2 ≤ k ≤ n and 0 < r ≤ 1/32. There is no deterministic arbitrary-row assertion at zero threshold. The upper-bound comparison keeps the cited conditions on resolution, threshold and saturation. No claim of matching every logarithm or of decoding efficiency.

## Review and licensing

The proofs, programs and text were produced with heavy use of AI systems. Two independent reviews, both by AI systems, re-derived the proofs. The first also revised the text. No human expert or journal has reviewed this work.

The code is under MIT and the text under CC BY 4.0. See [LICENSE](LICENSE).
