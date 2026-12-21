"""Exact checks for the cost of an early refusal.

Bit masks record ordinary failures, so zero is the all-pass record. The
level-set calculation exhausts small cubes. The character and probability
calculations test finite instances of the quantum and classical arguments.
"""

from collections import Counter
from math import comb


def cuts(m: int) -> tuple[int, int]:
    """Minimize over the odd side for every admissible even side and L."""
    even = [x for x in range(1 << m) if x.bit_count() % 2 == 0]
    index = {x: i for i, x in enumerate(even)}
    odd_neighbors = [
        sum(1 << index[x ^ (1 << j)] for j in range(m))
        for x in range(1 << m)
        if x not in index
    ]
    tested = 0
    tight: set[int] = set()
    # Bit 0 of the selection includes the all-pass record.
    for selected in range(1, 1 << len(even), 2):
        size = selected.bit_count()
        degrees = [(adj & selected).bit_count() for adj in odd_neighbors]
        for limit in range(1, min(m - 1, len(even) - size) + 1):
            # Multiply b + lambda*s by m(L+1). For each odd vertex,
            # exclude it (d crossing edges) or include it (m-d edges).
            penalty = m * (limit - 1)
            score = penalty * size + sum(
                min((limit + 1) * d, (limit + 1) * (m - d) - penalty)
                for d in degrees
            )
            assert score >= 2 * m * limit
            if score == 2 * m * limit:
                tight.add(limit)
            tested += 1
    assert tight == set(range(1, m))
    return tested, tested * (1 << len(odd_neighbors))


def leaves(m: int) -> int:
    """Count even records in every classical leaf leaving a bit unread."""
    even = [x for x in range(1 << m) if x.bit_count() % 2 == 0]
    count = 0
    for mask in range((1 << m) - 1):
        cells = Counter(x & mask for x in even)
        assert len(cells) == 1 << mask.bit_count()
        assert set(cells.values()) == {1 << (m - 1 - mask.bit_count())}
        count += len(cells)
    return count


def gram(n: int) -> int:
    """Inner products of all distance classes of middle-layer columns."""
    k = n // 2
    assert n == 2 * k + 1
    for j in range(1, k + 1):
        # Count k-subsets according to overlap with the 2j disagreements.
        dot = sum(
            (-1) ** i * comb(2 * j, i) * comb(n - 2 * j, k - i)
            for i in range(min(k, 2 * j) + 1)
        )
        scale = comb(n, k)
        assert dot * comb(n, 2 * j) == scale * (-1) ** j * comb(k, j)
        assert n * abs(dot) <= scale
        if j in (1, k):
            assert n * abs(dot) == scale
    return k


def orthogonality(m: int) -> int:
    """Check the two Walsh support arguments for early quantum refusals."""
    n = m if m % 2 else m + 1
    h = (m + 1) // 2
    full = (1 << m) - 1
    # Squaring any amplitude of degree < h leaves no parity coefficient.
    # For even m the same holds after multiplying by any one character
    # of degree one, so the two parity classes have equal first moments.
    early = [s for s in range(1 << m) if s.bit_count() < h]
    products = {s ^ t for s in early for t in early}
    assert full not in products
    if m % 2 == 0:
        assert all((full ^ (1 << i)) not in products for i in range(m))
    middle = [s & full for s in range(1 << n) if s.bit_count() == n // 2]
    low = [s for s in range(1 << m) if s.bit_count() <= h - 2]
    # A product of two characters sums to zero over the even side unless
    # the product is the constant or the full parity character.
    for s in low:
        assert all((s ^ t) not in (0, full) for t in middle)
    return len(low) * len(middle)


def phase(m: int, t: int) -> list[int]:
    """Squared projection amplitudes with the common denominator cleared."""
    target = 3  # the first two ordinary grades failed
    amplitudes = [
        int(s.bit_count() <= t and (m % 2 or (s.bit_count() - t) % 2 == 0))
        for s in range(1 << m)
    ]
    norm = sum(amplitudes)
    assert norm == 1 << (m - 1 if m % 2 else m - 2)
    # Walsh transform of the selected subset indicators. The projection
    # amplitude at x is this character sum at x XOR target divided by norm.
    for i in range(m):
        bit = 1 << i
        for x in range(1 << m):
            if not x & bit:
                a, b = amplitudes[x], amplitudes[x | bit]
                amplitudes[x], amplitudes[x | bit] = a + b, a - b
    result = []
    for x in range(1 << m):
        a = amplitudes[x ^ target]
        assert abs(a) <= norm
        if x.bit_count() % 2 == 0:
            expected = int(x == target)
            if m % 2 == 0 and x ^ target == (1 << m) - 1:
                expected = (-1) ** t
            assert a == norm * expected
        result.append(a * a)
    assert sum(result) == 2 * (1 if m % 2 else 2) * norm**2
    return result


def audit(m: int, f: list[int], refusal: list[int]) -> tuple[int, int]:
    """Return the sum of panel distances and C, clearing denominators."""
    # Each ordinary record has weight 2g. Direct service contributes the
    # counts below. A fresh fair answer contributes (g,g) on every record.
    g = f[0]
    nu = [(-1) ** x.bit_count() * a for x, a in enumerate(f)]
    direct = [(g + z, g - z) for z in nu]
    assert all(min(row) >= 0 for row in direct)
    assert sum(row[1] for row in direct) == g * (1 << m)
    assert g - direct[0][1] == g
    twice_tv = 0
    for i in range(m):
        bit = 1 << i
        for x in range(1 << m):
            if not x & bit:
                for a, b in zip(direct[x], direct[x | bit], strict=True):
                    twice_tv += abs(a + b - 2 * g)
    assert twice_tv % 2 == 0
    assert sum(refusal) > 0
    assert sum((-1) ** x.bit_count() * p for x, p in enumerate(refusal)) == 0
    cost = sum(p * max(z, 0) for p, z in zip(refusal, nu, strict=True))
    return twice_tv // 2, cost


def witness(m: int, t: int, quantum: bool) -> None:
    """Construct a gate and a law attaining the claimed zero-cost ratio."""
    if quantum:
        limit = m - 1 if t < (m + 1) // 2 - 1 else (1 if m % 2 else 2)
    else:
        limit = min(m - 1, 1 << (m - 1 - t))
    records = range(1 << m)
    if limit == m - 1:
        refusal = [x & 1 for x in records]
        f = [int(x in (0, 2)) for x in records]
    else:
        if quantum:
            refusal = phase(m, t)
        else:
            refusal = [int(x & ((1 << t) - 1) == 1) for x in records]
        excluded = {x for x in records if x.bit_count() % 2 == 0 and refusal[x]}
        assert 0 not in excluded and len(excluded) == limit
        f = [int(x not in excluded) for x in records]
        f[0] = limit + 1
    total, cost = audit(m, f, refusal)
    assert cost == 0
    assert total * (limit + 1) == 2 * limit * m * f[0]


def main() -> None:
    tested = [cuts(m) for m in range(2, 6)]
    print("Odd-side minimizations over (even set, L)", sum(a for a, _ in tested))
    print("(Cut, L) cases covered through m = 5", sum(b for _, b in tested))
    print("Classical leaves through m = 10", sum(leaves(m) for m in range(2, 11)))
    distances = sum(gram(n) for n in range(3, 130, 2))
    print("Gram distance classes through N = 129", distances)
    print("Orthogonal character pairs", sum(orthogonality(m) for m in range(3, 13)))
    classical = quantum = quantitative = 0
    for m in range(2, 13):
        for t in range(1, m):
            witness(m, t, False)
            classical += 1
        for t in range(1, (m + 1) // 2):
            witness(m, t, True)
            quantum += 1
        # For the bound at positive C, refuse on the edge {2,3} only.
        refusal = [int(x in (2, 3)) for x in range(1 << m)]
        for d in range(9):
            f = [16 - d] * (1 << m)
            f[0], f[3] = 16, 16 - 2 * d
            total, cost = audit(m, f, refusal)
            assert total == 2 * m * d
            assert 2 * m * cost == (m * f[0] - total) * sum(refusal)
            quantitative += 1
    print("Sharp witnesses through m = 12, classical", classical, "quantum", quantum)
    print("Quantitative equality cases", quantitative)


if __name__ == "__main__":
    main()
