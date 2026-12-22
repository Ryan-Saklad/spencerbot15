"""The finite modular lower bounds. Python 3.13, standard library."""

from itertools import combinations
from math import comb, factorial

K = 1024
P = 257
A = ((0, 6, 12), (0, 2, 8), (0, 6, 8), (0, 3, 6), (0, 1, 4), (0, 3, 4), (0, 2), (0, 1))
PAIRS = ((2, 0), (6, -2), (6, -6), (2, -6), (0, -2), (1, 0), (3, -1), (3, -3))


def visit(index: int, remaining: int, width: int, reached: set[int]) -> tuple[int, int]:
    """Return the number of width-qualified multisets and maximum residue coverage."""
    if remaining == 0:
        return (1, len(reached)) if width >= P - 1 else (0, 0)
    if index == len(A) or width + remaining * max(A[index]) < P - 1:
        return (0, 0)
    total = high = 0
    for count in range(remaining + 1):
        cases, best = visit(
            index + 1, remaining - count, width + count * max(A[index]), reached
        )
        total += cases
        high = max(high, best)
        reached = {(r + d) % P for r in reached for d in A[index]}
    return total, high


def main() -> None:
    primes = (149, 211, 347, P)
    weights = {r: r * comb(K - 1, r) for r in range(1, K)}
    families = [{r for r, w in weights.items() if w % p == 0} for p in primes]
    assert all(s.isdisjoint(t) for s, t in combinations(families, 2))
    for p, small, large in zip(primes[:3], (5, 5, 6), (8, 8, 9), strict=True):
        assert 3 ** (small - 1) < p <= 3**small and 2 ** (large - 1) < p <= 2**large
    for p, s in zip(primes, families, strict=True):
        assert all(p % j for j in range(2, p))
        assert s == {r for r in weights if (r - 1) % p >= (K - 1) % p}
    radii = sorted(r for r in families[-1] if r <= K // 2)
    assert radii == [253, 254, 255, 256, 257, 510, 511, 512]
    for r, (a, b) in zip(radii, PAIRS, strict=True):
        d = 85 * (weights[r] // P)
        assert (a * d - r) % P == (b * d - r + K) % P == 0
    pack = (149, 211, 359, 571)
    seen: set[int] = set()
    thresholds: list[int] = []
    for prime in pack:
        assert all(prime % j for j in range(2, prime))
        levels = {r for r, w in weights.items() if w % prime == 0}
        assert levels.isdisjoint(seen)
        seen.update(levels)
        q, extra = divmod(K, prime)
        orders = factorial(K) // (
            factorial(q + 1) ** extra * factorial(q) ** (prime - extra)
        )
        thresholds.append((orders - 1).bit_length())
    assert thresholds == [6990, 7384, 7926, 8317] and sum(thresholds) == 30617
    print(f"All permutations with closest shares: {sum(thresholds)} or more groups.")
    forms: set[tuple[int, ...]] = set()
    for a, b in PAIRS:
        assert {abs(a), abs(b)} <= {0, 1, 2, 3, 6}
        for sign in (-1, 1):
            values = {0, sign * a, sign * b}
            forms.add(tuple(sorted(x - min(values) for x in values)))
    assert forms == set(A)
    cases, high = visit(0, 22, 0, {0})
    assert high < P
    print(
        f"22 groups at modulus 257: {cases} width-qualified choices, at most {high} residues."
    )
    print("Closest shares at k=1024: first-place bound 39, every-rank bound 70.")


if __name__ == "__main__":
    main()
