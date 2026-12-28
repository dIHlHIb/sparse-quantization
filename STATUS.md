# Lean coverage

Copyright (c) 2026 dIHlHIb. Code and tests are MIT. Text is CC BY 4.0.

Theorem 1 is **not** proved in Lean. The table lists the steps that are. The finite information obstruction (1) holds for every positive word width, every block count and every nonempty finite list of arbitrary integer-valued observations of the word. There is no upper bound on the bin count. All names below are in `Words`.

| Claim | Status | Lean result |
|---|---|---|
| Signed alphabet, all words once and population size | PROVED | `word_spec`, `multiplicity_one`, `word_count` |
| Hamming changes give at least twice as much squared distance in amplitude units | PROVED | `separation` |
| Closed radius d/4 ball and collision-free fiber bounds for q = 2 or q ≥ 4 | PROVED | `mass_sum`, `letter_bound`, `ball_bound`, `fiber_bound` |
| Equation (1) as an integer inequality and the low-information implication by contraposition | PROVED | `integer_amgm`, `information`, `collision_of_low_information` |
| Exact row second moment for signed blocks, integer coefficients | PROVED | `rowMoment` |
| Floors defining d and width, used positions between n/4 and n−3 for rational k, r | PROVED | `cutoff` |
| Integer comparisons of the final exponent and deterministic budget constants | PROVED | `randomExponent`, `fixedBudget` |
| Phaseless and translated grid observations | PROVED in part | `phase`, `grid`, `ties`, `exampleLow`, `exampleSeparated` include exact integer tests of both threshold conventions and Euclidean floor with positive step |
| Single-base coordinate embedding and sign separation | PROVED under scalar and scale hypotheses | `embeddedCollision` |
| Failure probability from row moments | CONDITIONAL | `collisionTail` |
| Equation (2), kernel integral, cap and Gaussian estimates, sample scales and decoding error | NOT covered | Paper arguments |

### Scope of the two additional theorems

The statements `EmbeddingStatement` and `TailStatement` occur before their
proofs in [Main.lean](lean/Main.lean). The first takes the algebra and
order rules in `ScalarLaws` as hypotheses, with the usual absolute value
over the reals as the intended interpretation. For the random models put
b = √(1−r²), a = r/√d, K = √k, s = K/16. Supply the elementary conditions
in `Scale`, including r² ≤ b², d r² ≤ s², 1+s ≤ K and space for d blocks of width w
plus one coordinate. The construction puts b first and pads unused
coordinates with zero at the end. The block locations are fixed before
choosing the word. The proof computes the squared distance of the full
lists as a² times `square`. It proves both signs have squared distance
at least r²/2. No distributional assumption enters this step.

For the second result use nonnegative real values for P. The elementary
order and power laws in `NonnegativeLaws` are hypotheses. With N words,
`RowRoot` specifies Z by Z^(40N) Dᵢ^10 = (N^10)^N where Dᵢ is the
single-row multiplicity product. Thus Z = exp(Hᵢ/4). Likewise the
positive A satisfies (A²)^(40N) = N^N, so A = exp(J/80).
Lean multiplies the root equations, proves that failure forces the
product of the Z values to be at least A², and proves the Markov step
giving Pr(failure) A ≤ 1. The logarithmic interpretations and existence
of these roots are external.

The outside integration facts are monotonicity and the integral of a
scaled indicator, with measurability and integrability to be justified
for the design, and expectation factorization from independence.
The model-specific hypotheses are E Zᵢ ≤ Bᵢ and ∏ Bᵢ ≤ A. Deriving them
requires the paper's bin entropy and integral estimates, the distribution
of the offsets or Gaussian projections, and the exponential budget
comparison. The generic result alone gives no unconditional probability
bound for either distribution.

In the code, collision means equal data and at least d/4 changed blocks. A letter 2i or 2i+1 chooses a negative or positive entry at position i. `square` sums 0, 4 or 2 per block for equal letters, opposite signs at one position or different positions. Its physical scale is r²/d. The example with low information has n = 6, k = 2, r = 1/32 and two constant observations on eight words. A separate one-block grid distinguishes all four letters.

For the entropy comparison write N for the word population here, m for the row count and P for `denominator`. Each word contributes the product over rows of the number of words matching that row's output. Consequently P is the product over rows and occupied bins of c^c for bin multiplicity c. The Lean conclusion P^10 N^N ≤ (N^(10m))^N expresses the sum of row entropies ≥ log(N)/10. The proof double-counts independently chosen row matches and proves the needed integer AM–GM inequality. The logarithmic interpretation is external.

Run `sh check.sh` with Lean 4.19.0 and Std. Kernel reduction checks the examples. No native decision procedure is used. The audit allows only propositional extensionality, quotient soundness and classical choice. The negative tests change the distance constant, the entropy exponent and a negative grid bin.
