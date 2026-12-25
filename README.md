# Uniform recovery from phaseless bits and dithered scalar measurements

GitHub user dIHlHIb

[Chen, Mazumdar and Yuan](https://arxiv.org/pdf/2607.06750#page=22) ask for lower bounds matching the cube-root error powers in two models. [Erol's first paper](https://doi.org/10.5281/zenodo.25399388) uses sparse support entropy. It also notes that its bound covers multi-bit quantizers with ±1 rows, counted by comparator levels, and that independent dithers give an exponentially small failure probability. The same author's later [symmetric collision theorem](https://doi.org/10.5281/zenodo.25410597) also implies the basic dithered grid obstruction in the ball by shrinking the two signals. We explain this implication in the [paper](paper.pdf).

The result here puts both signals on the real unit sphere, separated even up to sign. In dimension n at least k/r² the necessary row count at error scale r has order at least k r⁻³ log(e n r²/k) for Gaussian phaseless bits, and that quantity times the grid step for uniformly dithered scalar measurements. Theorem 1 gives the dimension cutoff, probability, deterministic positive-threshold version and row normalization. The grid bound counts rows even with infinitely many bins.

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
