"""Integer-grid check of simultaneous stability for all one-zero neighbors."""

from itertools import combinations
from math import comb, prod


def slacks(n: int, roots: tuple[int, ...]) -> None:
    """Compare polynomial slacks directly, clearing positive denominators."""
    m, k = n - 1, len(roots)
    upper_den = prod(n - a for a in roots)
    lower_den = prod(m - a for a in roots if a != m)
    assert upper_den > 0 and lower_den > 0
    for x in range(n + 1):
        upper = prod(x - a for a in roots) - (x == n) * upper_den
        lower = (x == m) * lower_den
        if m in roots:
            lower -= prod(x - a for a in roots if a != m)
        assert 0 <= (n - x) * lower * upper_den <= (k + 1) * upper * lower_den


def sharpness(n: int) -> None:
    """At k=n-1 compare fair independent bits with the parity class containing 1^n."""
    # Both histograms use denominator 2^n and uniform placement within each layer.
    fair = [comb(n, x) for x in range(n + 1)]
    parity = [2 * w if (n - x) % 2 == 0 else 0 for x, w in enumerate(fair)]
    for r in range(n):
        moment = sum(comb(x, r) * w for x, w in enumerate(parity))
        assert moment == comb(n, r) * 2 ** (n - r)
    # Omitting one bit bounds the all-ones mass by 2^{1-n}.
    assert parity[n] == 2 and parity[n - 1] == 0
    deficit = parity[n] - fair[n]
    assert deficit > 0 and fair[n - 1] - parity[n - 1] == n * deficit


def main() -> None:
    count = points = 0
    for n in range(2, 19):
        for k in range(1, n):
            for roots in combinations(range(n), k):
                # Adjacent pairs counted from the right, with a lone zero if odd.
                if k % 2 and roots[0] != 0:
                    continue
                if any(roots[i] - roots[i - 1] != 1 for i in range(k - 1, 0, -2)):
                    continue
                slacks(n, roots)
                count += 1
                points += n + 1
        sharpness(n)
    print("Admissible root sets", count, "integer grid points", points)
    print("Sharp parity witnesses for n = 2 through 18")


if __name__ == "__main__":
    main()
