"""Exact residue and sumset certificates for the closest 1,024 shares.

A test costs two half-units when it has a dedicated set of group sizes.
The remaining tests cost one each. At most two units are spent per ruling.
"""

from math import comb, factorial, lcm

K = 1024
L = lcm(*range(1, K))
WEIGHTS = {r: L // (r * comb(K - 1, r)) for r in range(1, K // 2 + 1)}
# Prime, half-units, first place, one full row, all permutations.
TESTS = (
    (23, 2, 4, 6, 4545),
    (257, 2, 23, 45, 7599),
    (41, 1, 6, 6, 5343),
    (61, 1, 5, 6, 5874),
    (79, 1, 5, 7, 6210),
    (149, 1, 6, 8, 6990),
    (223, 1, 5, 8, 7441),
    (347, 1, 7, 10, 7899),
    (353, 1, 7, 10, 7912),
)


def shapes(p: int, first: bool) -> list[tuple[int, ...]]:
    """Each support may be translated independently, and each bit reversed."""
    out: set[tuple[int, ...]] = set()
    for r, value in WEIGHTS.items():
        if value % p == 0:
            continue
        base = -r * value * pow(K, -1, p)
        for sign in (1, -1):
            a, b = (base * sign) % p, ((base + value) * sign) % p
            for term in [{0, a, b}] if first else [{0, a}, {0, b}]:
                out.add(min(tuple(sorted((x - y) % p for x in term)) for y in term))
    return sorted(out)


def covers(p: int, first: bool, n: int) -> bool:
    """Search all multisets. Bit j in the mask means j is reachable."""
    ts = shapes(p, first)
    growth = max(map(len, ts))
    full = (1 << p) - 1

    def visit(mask: int, left: int, start: int) -> bool:
        if mask.bit_count() * growth**left < p:
            return False
        if left == 0:
            return True
        for i in range(start, len(ts)):
            newer = mask
            for x in ts[i][1:]:
                newer |= ((mask << x) & full) | (mask >> (p - x))
            if visit(newer, left - 1, i):
                return True
        return False

    return visit(1, n, 0)


def check_257() -> None:
    # Check the short signed representatives in the preceding paper argument.
    m = 257
    scale = -K * pow(85 * (L // m), -1, m)
    values = []
    for r, weight in WEIGHTS.items():
        if weight % m:
            a = -r * weight * pow(K, -1, m)
            values.append(tuple((scale * x + 128) % m - 128 for x in (a, a + weight)))
    assert values == [
        (2, 0),
        (6, -2),
        (6, -6),
        (2, -6),
        (0, -2),
        (1, 0),
        (3, -1),
        (3, -3),
    ]
    assert 3 * 45 < 257 and 20 * 12 + 2 * 8 == 256 and 256 // 2 + 1 < 257
    assert 4 * 45 < 257 and 44 * 6 - 3 * 3 < 256


def test_half_price() -> None:
    assert all(L % (r * comb(K - 1, r)) == 0 for r in WEIGHTS)
    check_257()
    for v in WEIGHTS.values():
        assert sum(c for p, c, *_ in TESTS if v % p) <= 2
    for p, _, first, row, orders in TESTS:
        assert all(p % i for i in range(2, p))
        if p != 257:
            assert not covers(p, True, first - 1)
            assert not covers(p, False, row - 1)
        a, c = divmod(K, p)
        total = factorial(K) // (factorial(a) ** p * (a + 1) ** c)
        assert (total - 1).bit_length() == orders
        print(p, sum(v % p != 0 for v in WEIGHTS.values()), first, row, orders)
    half_units = [sum(t[1] * t[i] for t in TESTS) for i in range(2, 5)]
    print("Half-units", half_units)
    assert [(h + 1) // 2 for h in half_units] == [48, 79, 35979]


if __name__ == "__main__":
    test_half_price()
