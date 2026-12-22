"""Independent checks of the pedigree, transmission and survival computations."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb

import checks
from expansion import series
from lifetime_search import (
    BEST,
    COUPLES,
    SECOND,
    coarse,
    enclosure,
    integers,
    uniform_error,
)
from pedigrees import (
    Graph,
    census,
    circles,
    cuts,
    mixing,
    rename,
    reverse,
    three,
    trace_formula,
)


def direct_cases(n: int) -> set[Graph]:
    masks = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    return {
        g
        for g in product(masks, repeat=n)
        if all(sum(x >> i & 1 for x in g) == 2 for i in range(n))
    }


def test_orbits() -> None:
    from itertools import permutations

    for m in range(2, 6):
        wanted = direct_cases(m)
        for row in census(m):
            orbit = {rename(row.graph, p) for p in permutations(range(m))}
            assert len(orbit) == row.weight and orbit <= wanted
            wanted -= orbit
        assert not wanted


def histories(g: Graph) -> int:
    """Enumerate minimal histories explicitly on small graphs."""
    h = mixing(g)
    assert h
    full = (1 << len(g)) - 1
    paths: list[tuple[int, ...]] = [(u,) for u in range(1, full)]
    total = 1
    while paths:
        assert len(paths[0]) <= h
        total += len(paths)
        paths = [
            (*path, u)
            for path in paths
            for u in range(1, full)
            if all(not (u >> j & 1) or v & path[-1] == v for j, v in enumerate(g))
        ]
    return total


def test_cuts() -> None:
    for n in range(2, 6):
        for row in census(n):
            if row.depth:
                assert histories(row.graph) == row.count == cuts(reverse(row.graph))
                assert series(row.graph, 0) == (row.count,)
    for n in range(2, 13):
        ring = circles((n,))
        assert mixing(ring) == n - 1 and cuts(ring) == comb(2 * n - 1, n)
    assert mixing(COUPLES) == 3 and mixing(BEST) == 4
    assert cuts(COUPLES) == 4323 and cuts(BEST) == 3325


def test_three_generations() -> None:
    for m in range(2, 7):
        for row in census(m):
            r = F(1, 4)
            true_value = three(row.graph, r)
            assert true_value == trace_formula(row.parts, r)
            assert (true_value == trace_formula((m,), r)) == (row.parts == (m,))
            if m % 2 == 0:
                assert (true_value == trace_formula((2,) * (m // 2), r)) == (
                    max(row.parts) == 2
                )
    r = F(1, 2)
    assert three(circles((8,)), r) < three(BEST, r) < three(COUPLES, r)
    assert three(BEST, r) == three(SECOND, r)


def test_rates() -> None:
    for rule, g in zip(checks.RULES, ((3, 3, 12, 12), (3, 12, 3, 12)), strict=True):
        q = 5
        r = F(1, q)
        solver = checks.Survival(rule, r, 1)
        a, b = solver.interval(3)
        assert a <= (1 - three(g, r)) * checks.UNIT <= b
        if mixing(g):
            lo, hi = enclosure(g, q)
            assert lo <= checks.expected_time(rule, r, F()) <= hi
    assert uniform_error() == 6210
    lo, hi = enclosure(BEST)
    assert lo <= hi < coarse(8, 4, cuts(BEST), 100)
    assert lo > enclosure(SECOND)[1]
    assert lo > enclosure(COUPLES)[1]


def test_integer_kernel() -> None:
    for g in [COUPLES, BEST, SECOND, reverse(BEST), circles((8,))]:
        m = len(g)
        for s, row in enumerate(integers(g, 3)):
            if s == 0:
                continue
            counts = [(v & s).bit_count() for v in g]
            assert len(dict(row)) == len(row)
            for u, p in row:
                assert 0 < u < (1 << m) - 1
                num = 3 ** (2 * m - 2 * s.bit_count())
                for i, k in enumerate(counts):
                    if u >> i & 1:
                        num *= 3**k - 1
                assert p == num
            empty = 3 ** (2 * m - 2 * s.bit_count())
            full = empty
            for k in counts:
                full *= 3**k - 1
            assert empty + full + sum(v for _, v in row) == 3 ** (2 * m)


def test_reverse_and_split() -> None:
    assert rename(reverse(BEST), (7, 5, 3, 1, 6, 4, 0, 2)) == (
        3,
        48,
        6,
        96,
        9,
        192,
        12,
        144,
    )
    assert series(BEST, 6) == series(reverse(BEST), 6)
    assert series(SECOND, 6) == series(reverse(SECOND), 6)
    assert [b - a for a, b in zip(series(BEST, 5), series(SECOND, 5), strict=True)] == [
        0
    ] * 5 + [110]
    # Independent direct bounds at a very small rational omission probability.
    q = 10**12
    lo, hi = enclosure(BEST, q, digits=90)
    u, v = enclosure(SECOND, q, digits=90)
    assert 110 < (1 / v - 1 / lo) * q**21 < (1 / u - 1 / hi) * q**21 < 110 + F(1, 10**8)


def test_census_rows() -> None:
    from pedigrees import partitions

    a = list(census(8))
    table = []
    for part in partitions(8):
        z = [row for row in a if row.parts == part]
        t = [row.count for row in z if row.count is not None]
        table.append((len(z), len(t), min(t)))
    assert table == [
        (2550, 2550, 3331),
        (896, 828, 3557),
        (806, 752, 3328),
        (359, 334, 3325),
        (208, 164, 3785),
        (211, 167, 3550),
        (25, 11, 4323),
    ]
    assert sum(row.weight for row in a) == 187_530_840
    assert sum(row.weight for row in a if row.depth is not None) == 184_433_760


def test_contrasts() -> None:
    checks.common_shocks()
    for r in (F(1, 10), F(1, 2), F(9, 10)):

        def score(rule: checks.Rule, r: F = r) -> F:
            p = checks.transition(rule, r)
            return sum(
                (
                    p[-1][i] * p[i][j] * F(int(a > 0) + int(b > 0), 2)
                    for i in range(9)
                    for j, (a, b) in enumerate(checks.STATES)
                ),
                F(),
            )

        variance = (r * r + (1 - r * r) * r * r) ** 2 - (r * r + (1 - r * r) * r) ** 4
        assert score("across") - score("within") == variance > 0
