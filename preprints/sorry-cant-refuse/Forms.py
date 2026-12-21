"""Exact certificates for partial failure reporting, including a 64-bit serial number.

Use integer layer counts. A complete file has the same number of rows for
each l-subset of the m columns, with either table allowed on each subset.
No file is materialized, even for the largest instance.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, lcm, prod

type Layer = tuple[int, int]  # successes, copies of each pattern
type Table = tuple[Layer, ...]


def witnesses(h: int, c: int) -> tuple[tuple[int, ...], tuple[Q, ...]]:
    sites = (0, 1, *(c * i * i for i in range(1, h + 1)))
    signed = (
        Q(1),
        *(
            -prod((Q(u, u - t) for u in sites[1:] if u != t), start=Q(1))
            for t in sites[1:]
        ),
    )
    for k in range(h + 1):
        assert sum(z * (t**k) for t, z in zip(sites, signed, strict=True)) == 0
    return sites, signed


def design(h: int, c: int, m: int) -> tuple[int, Table, Table]:
    sites, w = witnesses(h, c)
    l = sites[-1]
    assert 2 <= h < l < m
    norm = sum((z for z in w if z > 0), Q(0))
    # Both laws have the same mean. A uniform placement of the l
    # active locations makes this a common probability on every column.
    marginal = sum((t * z for t, z in zip(sites, w, strict=True) if z > 0), Q(0)) / (
        m * norm
    )
    assert 0 < marginal < Q(1, 2)
    retain = 1 / (2 * (1 - marginal))
    prob = tuple(
        retain * z / (norm * comb(l, t)) for t, z in zip(sites, w, strict=True)
    )
    rows = lcm((1 - retain).denominator, *(z.denominator for z in prob))
    copies = tuple(int(z * rows) for z in prob)
    assert all(Q(k, rows) == z for k, z in zip(copies, prob, strict=True))
    common = int(rows * (1 - retain))
    low = tuple((t, z) for t, z in zip(sites, copies, strict=True) if z > 0)
    high = tuple((t, -z) for t, z in zip(sites, copies, strict=True) if z < 0)
    for table in [low, high]:
        assert common + sum(z * comb(l, t) for t, z in table) == rows
        assert Q(common, rows) + Q(l * ask(table, l, 1, 0), m * rows) == Q(1, 2)
    for hits in range(h + 1):
        for zeros in range(h + 1 - hits):
            assert ask(low, l, hits, zeros) == ask(high, l, hits, zeros)
    return rows, low, high


def ask(table: Table, l: int, p: int, n: int) -> int:
    # Fixed positions inside the active subset. A positive outside
    # kills the query on these rows. A negative outside has no effect.
    return sum(z * comb(l - p - n, t - p) for t, z in table if p <= t <= l - n)


def direct_check() -> None:
    # On the small cube evaluate every pattern, including all queries
    # that request both positive and negative literals.
    rows, low, high = design(2, 2, 10)
    assert rows > 0
    total = 0
    for table in [low, high]:
        layer = dict(table)
        file = [(x, layer.get(x.bit_count(), 0)) for x in range(256)]
        for form in product(range(3), repeat=8):
            p = sum(1 << i for i, a in enumerate(form) if a == 1)
            n = sum(1 << i for i, a in enumerate(form) if a == 2)
            assert ask(table, 8, p.bit_count(), n.bit_count()) == sum(
                z for x, z in file if x & (p | n) == p
            )
            total += 1
    print("Direct checks of mixed intersections on two eight-bit tables", total)
    # Also check the survival rule on every placement for ten columns,
    # for one canonical form of every possible pair of literal counts.
    placements = tuple(sum(1 << i for i in sel) for sel in combinations(range(10), 8))
    tested = 0
    for p in range(11):
        for n in range(11 - p):
            yes = (1 << p) - 1
            no = ((1 << n) - 1) << p
            for R in placements:
                if yes & ~R or p + (no & R).bit_count() > 2:
                    continue
                j = (no & R).bit_count()
                assert ask(low, 8, p, j) == ask(high, 8, p, j)
                tested += 1
    print("Matched restriction and form cases", tested)


def seeded_forms() -> None:
    """Check the 256-bit seed example without constructing the files."""
    m, b, h, c = 1 << 34, 1 << 20, 256, 11
    positions, weights = witnesses(h, c)
    l = positions[-1]
    assert l == 720896 and 6 * l < m and b * l == 44 * m
    # Weights from evaluation at zero minus its signed interpolant.
    # Check a common denominator and the moment cancellation independently.
    common = comb(2 * h, h) * prod(t - 1 for t in positions[2:])
    assert common < 1 << 5632
    coeff = [int(common * x) for x in weights]
    assert all(x == Q(a, common) for x, a in zip(weights, coeff, strict=True))
    assert coeff[0] == common and coeff[1] < 0
    for i, a in enumerate(coeff[2:], 1):
        t = c * i * i
        assert a * (t - 1) * comb(2 * h, h) == (
            (-1) ** (i + 1) * 2 * common * comb(2 * h, h - i)
        )
    scale = sum(a for a in coeff if a > 0)
    assert 110 * scale < 137 * common
    moment = sum(t * a for t, a in zip(positions, coeff, strict=True) if a > 0)
    # Each layer weight is divisible by its number of placements once we
    # multiply by l!. Keep that factor implicit. Both signs use the same
    # all-ones padding. All row counts are integers by construction.
    rows = 2 * (m * scale - moment)
    pad = m * scale - 2 * moment
    assert pad >= 0 and pad + m * scale == rows
    assert 2 * (pad + moment) == rows
    gap = Q(m * common, rows)
    assert gap > Q(55, 137)
    # l! * binomial(m, l) <= m**l, so this many bits suffice for the file size.
    bits = rows.bit_length() + 34 * l
    assert bits <= 3 * 8 * (1 << 20)
    # Exponential Markov bound. exp(1) < 11/4 by the exponential series.
    assert Q(8, 3) + Q(1, 24) * Q(5, 4) < Q(11, 4)
    bad = Q(11, 4) ** 220 / (6**257)
    assert bad < Q(1, 1 << 343)
    cap = 1 << 334
    assert 1 - cap * bad > Q(511, 512)
    assert Q(511, 512) * Q(55, 137) / 4 > Q(1, 10)
    assert (1 << 64) * (1 << 270) == cap
    assert (1 << 64) * (1 << 256) < cap
    print("Identical files: 257 matching moments including order zero.")
    print("Bits sufficient for the row count", bits)
    print("Per-form exception below 2^-343. Combined budget 2^334.")
    print("At most 2^64 forms and 270 tosses have probability at most 2/100")
    print("on the tied input under a uniform 99/100 reliability requirement.")


def main() -> None:
    direct_check()
    h, c, m, b = 12, 16, 1 << 34, 1 << 20
    l = c * h * h
    rows, low, high = design(h, c, m)
    assert high[0][0] > 0 and low[0][0] == 0
    # The high law covers every row. The low law misses all copies of
    # its zero pattern even after the common all-ones correction.
    difference = Q(low[0][1], rows)
    assert difference > Q(44, 100)
    rho = max(comb(b, h + 1 - p) for p in range(h + 2)) * Q(l, m) ** (h + 1)
    assert rho == comb(b, h + 1) * Q(l, m) ** (h + 1) and rho < Q(1, 1 << 69)
    size = rows * comb(m, l)
    assert size.bit_length() == 59005 and size % 2 == 0
    advantage = Q(31, 32) * difference / 4
    assert advantage > Q(1, 10)
    assert Q(1) - (1 << 64) * rho > Q(31, 32)
    assert rho / 2 < Q(1, 1 << 70)
    print("Columns", m, "active", l, "failure boxes", b)
    print(
        "Common file size in bits",
        size.bit_length(),
        "of which per-restriction size",
        rows.bit_length(),
    )
    print("Coverage gap above 44/100. Bad restriction fraction below 2^-69.")
    print("After 2^64 exact deterministic queries the two regret gaps exceed 1/10.")
    print(
        "At additive error 2^-70 a single midpoint oracle works for both file orders."
    )
    seeded_forms()


if __name__ == "__main__":
    main()
