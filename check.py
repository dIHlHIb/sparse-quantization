"""Integer checks of the finite entropy, metric and scalar integration steps."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod

SCALE = 1 << 16


@lru_cache(None)
def exp_upper(counts):
    # For frequencies c/M, exp(H/4)^(4M) = M^M / product c^c.
    # Return the ceiling in units of 1/SCALE by integer comparisons only.
    m = sum(counts)
    power = 4*m
    target = m**m * SCALE**power
    divisor = prod(c**c for c in counts)
    lo, hi = SCALE-1, SCALE*len(counts)
    while hi-lo > 1:
        j = (lo+hi)//2
        if j**power * divisor >= target:
            hi = j
        else:
            lo = j
    assert lo**power * divisor < target <= hi**power * divisor
    return hi


def bound(outputs):
    return exp_upper(tuple(sorted(Counter(outputs).values())))


def check_volumes():
    cases = 0
    for d in range(1, 81):
        for q in range(2, 66, 2):
            volume = sum(comb(d, j)*(q-1)**j for j in range(d//4+1))
            assert volume**10 <= q**(9*d)
            cases += 1
    return cases


def alphabet(d, width):
    letters = [tuple(sign*(j == i) for j in range(width))
               for i in range(width) for sign in (-1, 1)]
    words = [sum(parts, ()) for parts in product(letters, repeat=d)]
    # Integer coordinates in units of the nonzero block amplitude.
    for a, b in combinations(words, 2):
        distance2 = sum((x-y)**2 for x, y in zip(a, b))
        changes = sum(a[i:i+width] != b[i:i+width] for i in range(0, len(a), width))
        assert distance2 >= 2*changes
        assert 4*changes < d or 2*distance2 >= d
    return words


def grid(values, step):
    # Translate the input by z on [0,step]. Each value crosses one boundary.
    cuts = sorted({0, step} | {-u % step for u in values})
    def at(twice_z):
        bins = [(2*u+twice_z)//(2*step) for u in values]
        h = bound(bins)
        assert bound(max(-1, min(1, x)) for x in bins) <= h
        return h
    for t in cuts:
        at(2*t)  # ties lie on a null set for integration
    return sum((b-a)*(at(a+b)-SCALE) for a, b in zip(cuts, cuts[1:]))


def phase(values, threshold):
    # Real projection z in [-9,9], with boundaries z = +/-threshold - u.
    cuts = {-9, 9}
    for u in values:
        for t in (-threshold, threshold):
            if -9 < t-u < 9:
                cuts.add(t-u)
    cuts = sorted(cuts)
    def at(twice_z, closed):
        y = [abs(2*u+twice_z) for u in values]
        h = bound(v >= 2*threshold if closed else v > 2*threshold for v in y)
        fine = [(-1 if 2*u+twice_z < 0 else 1)
                if (v >= 2*threshold if closed else v > 2*threshold) else 0
                for u, v in zip(values, y)]
        assert h <= bound(fine)
        return h
    for t in cuts:
        at(2*t, False)
        at(2*t, True)
    return sum((b-a)*(at(a+b, True)-SCALE) for a, b in zip(cuts, cuts[1:]))


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    print("Hamming volumes:", check_volumes())
    cases = grids = phases = zeros = 0
    for d, width in [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1), (4, 1)]:
        words = alphabet(d, width)
        for row in product((0, 1, 3), repeat=d*width):
            v = [sum(a*b for a, b in zip(row, w)) for w in words]
            moment = sum(x*x for x in v)
            assert sum(v) == 0
            assert moment*width == len(v)*sum(a*a for a in row)
            cases += 1
            zeros += (moment == 0)
            # Test the integrated excess of exp(H/4) above one.
            # Compare squares to avoid evaluating the standard deviation.
            for step in (1, 2, 5, 11, 29):
                integral = grid(v, step)
                assert integral**2*len(v) <= (6*SCALE)**2*moment
                grids += 1
            for threshold in (1, 2, 4, 8, 23):
                integral = phase(v, threshold)
                assert integral**2*len(v) <= (12*SCALE)**2*moment
                phases += 1
    print("Projection tables, zero variance:", cases, zeros)
    print("Grid integrals, phase integrals:", grids, phases)


if __name__ == "__main__":
    main()
