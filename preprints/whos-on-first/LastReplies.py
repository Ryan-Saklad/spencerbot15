"""Integer bounds for three correct replies from two genuine bylines.

A profile with m disagreements is a union of alternating cycles on 2m
vertices, plus k-m common pairs. All polynomial lists start at degree zero.
"""

from fractions import Fraction
from itertools import permutations
from math import comb, factorial

K = 1024
WIN = 511


def cycle(m: int) -> list[int]:
    """Matchings in C_{2m}. C_2 has two parallel choices."""
    if not m:
        return [2]
    result = [1]
    for j in range(m):
        a, b = divmod(
            result[-1] * (2 * m - 2 * j) * (2 * m - 2 * j - 1),
            (j + 1) * (2 * m - j - 1),
        )
        assert b == 0
        result.append(a)
    return result


def multiply_cycle4(p: list[int]) -> list[int]:
    out = [0] * (len(p) + 2)
    for j, x in enumerate(p):
        out[j] += x
        out[j + 1] += 4 * x
        out[j + 2] += 2 * x
    return out


def coefficient_bounds(m: int, upper: list[int]) -> tuple[list[int], list[int]]:
    """Return current lower and upper coefficient bounds."""
    if not m:
        return [1], [1]
    lo = cycle(m)
    hi = lo if m < 4 else multiply_cycle4(upper)
    assert len(lo) == len(hi)
    assert all(a <= b for a, b in zip(lo, hi, strict=True))
    return lo, hi


def merge_check(weights: list[int]) -> None:
    """Splitting off any smaller cycle of 2a vertices strictly increases failures."""
    for a in range(2, WIN // 2 + 1):
        h = WIN - 2 * a
        # The residual graph may include a parallel pair. A constant factor
        # of two from equal merged cycles has no effect on the sign.
        low = cycle(h) if h else [1]
        diff = 0
        for j, bottom in enumerate(low):
            top = comb(h, j) << j
            assert bottom <= top
            diff += weights[2 * a + j] * (-top if j % 2 else bottom)
        assert diff > 0


def small_check() -> None:
    """Independent direct check of every second form with six authors."""
    n = 6
    forms = list(permutations(range(n)))
    for second in forms:
        seen: set[int] = set()
        poly = [1]
        for x in range(n):
            if x in seen or x == second[x]:
                continue
            y, length = x, 0
            while y not in seen:
                seen.add(y)
                length += 1
                y = second[y]
            out = [0] * (len(poly) + length)
            for j, c in enumerate(cycle(length)):
                for i, a in enumerate(poly):
                    out[i + j] += a * c
            poly = out
        d = n - len(seen)
        rejected = sum(
            (-1) ** (j + i)
            * a
            * comb(d, i)
            * factorial(n - i - j)
            * ((j - 1) * (j - 2) // 2 - i)
            for j, a in enumerate(poly)
            for i in range(d + 1)
        )
        actual = sum(
            sum((x == i) + (x == second[i]) for i, x in enumerate(order)) <= 2
            for order in forms
        )
        assert rejected == actual
    print("Every pair of forms with the first fixed checked at six names.")


def asymptotic_check() -> None:
    """Separate the three extrema by rational bounds on the probabilities."""

    def series(x: Fraction, last: int) -> Fraction:
        # Alternating remainder for exp(-x), all arguments in [0,2].
        return sum(((-x) ** j / factorial(j) for j in range(last + 1)), Fraction(0))

    low, high = Fraction(65270, 100000), Fraction(65271, 100000)
    assert 3 * low**2 - low**3 < 1 < 3 * high**2 - high**3
    sqrt_low, sqrt_high = Fraction(17320508, 10**7), Fraction(17320509, 10**7)
    assert sqrt_low**2 < 3 < sqrt_high**2
    other = [
        (1 + low**3) * series(high, 15),
        3 * series(Fraction(3, 2), 15),
        2 * series(Fraction(1), 15),
        5 * series(Fraction(2), 15),
    ]
    assert min(other) > Fraction(665, 1000)
    best_low = (2 - 1 / (3 * sqrt_low)) * series(Fraction(1), 15)
    best_high = (2 - 1 / (3 * sqrt_high)) * series(Fraction(1), 16)
    assert Fraction(6649595, 10**7) < best_low < best_high < Fraction(6649605, 10**7)
    print("Unrestricted limiting fraction rounds to 0.335040.")


def main() -> None:
    asymptotic_check()
    small_check()
    # G_D(n) counts permutations of n avoiding D specified diagonal cells.
    # Free one cell via G_D(n) = G_{D+1}(n)+G_D(n-1).
    der = [1, 0]
    for n in range(2, K + 2):
        der.append((n - 1) * (der[-1] + der[-2]))
    tab = [0] * (K + 2)
    tab[K + 1] = der[K + 1]
    total = factorial(K)
    upper = [[1], [1]]
    best = total
    champion = -1
    second = total
    for m in range(K + 1):
        d = K - m
        tab[d] = der[d]
        for n in range(d + 1, K + 2):
            tab[n] += tab[n - 1]
        if m == 1:
            continue
        lo, hi = coefficient_bounds(m, upper[m % 2])
        upper[m % 2] = hi
        weights = [
            ((j - 1) * (j - 2) // 2) * tab[K - j]
            + (tab[K - j + 1] - (K - j + 1) * tab[K - j])
            for j in range(m + 1)
        ]
        assert min(weights) >= 0
        bound = sum(w * (-hi[j] if j % 2 else lo[j]) for j, w in enumerate(weights))
        if m == WIN:
            merge_check(weights)
            best = sum(w * (-lo[j] if j % 2 else lo[j]) for j, w in enumerate(weights))
            continue
        if bound < second:
            second, champion = bound, m
    assert tab[K] == total and best < second
    print("All 1023 feasible disagreement counts checked for 1024 names.")
    print("Every split at 511 disagreements strictly increases rejections.")
    print("The unique optimal cycle type has 513 fixed points and one 511-cycle.")
    print("Surviving fraction, rounded down to 15 decimals:")
    print(f"0.{10**15 * (total - best) // total:015d}")
    print("Closest competing lower bound on rejections at", champion, "disagreements.")


if __name__ == "__main__":
    main()
