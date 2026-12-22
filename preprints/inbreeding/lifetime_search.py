"""Rigorous bounds on the mean time to lose one skill, starting from all carriers.

Computations use integers throughout and require no external dependencies.
"""

from fractions import Fraction as F
from functools import cache
from math import comb

from pedigrees import Case, Graph, census, circles, cuts, mixing

BEST = (3, 12, 48, 192, 6, 9, 96, 144)
COUPLES = (3, 12, 48, 192, 3, 12, 48, 192)

type Sparse = list[list[tuple[int, int]]]


def integers(g: Graph, q: int) -> Sparse:
    """Nonempty rows and nonempty proper columns of P times q^(2m), at r = 1/q."""
    m = len(g)
    full = (1 << m) - 1
    out: Sparse = [[]]
    for s in range(1, full + 1):
        a = [(0, q ** (2 * (m - s.bit_count())))]
        for j, b in enumerate(g):
            k = (s & b).bit_count()
            if k:
                factor = q**k - 1
                a.extend([(u + (1 << j), w * factor) for u, w in a])
        if a[-1][0] == full:
            a.pop()
        out.append(a[1:])
    return out


@cache
def overhead(m: int, h: int, q: int) -> F:
    """An omission-free block of h rounds is enough to reach the full state."""
    return h * F(q, q - 1) ** (2 * m * h)


def coarse(m: int, h: int, c: int, q: int) -> F:
    """Upper bound using the disjoint paths to extinction before returning to full."""
    survival = 1 - F(1, q * q)
    return (
        (1 + (1 - survival**m) * overhead(m, h, q))
        * F(q) ** (2 * m)
        / (c * survival ** (m * h))
    )


def enclosure(
    g: Graph, q: int = 100, below: F | None = None, digits: int = 16
) -> tuple[F, F]:
    """Enclose E T or prove E T below a threshold by lower-bounding the excursion loss."""
    h = mixing(g)
    m = len(g)
    assert q >= 2 and h is not None
    r = overhead(m, h, q)
    a = integers(g, q)
    denom = q ** (2 * m)
    size = 1 << m
    unit = denom * 10 ** (digits + 16)
    hit = [unit // q ** (2 * s.bit_count()) for s in range(size)]
    v = hit[:]
    w = [unit] * size
    tol = 10**digits
    for _ in range(1000):
        old_v, old_w = v, w
        v = [
            hit[i] + sum(y * old_v[j] for j, y in row) // denom
            for i, row in enumerate(a)
        ]
        w = [unit + sum(y * old_w[j] for j, y in row) // denom for row in a]
        dw = max(x - y for x, y in zip(w, old_w, strict=True))
        hi = (w[-1] + r * (dw + 1)) / v[-1]
        if below is not None and hi < below:
            return F(0), hi
        dv = max(x - y for x, y in zip(v, old_v, strict=True))
        lo = w[-1] / (v[-1] + r * (dv + 1))
        if hi * tol <= lo * (tol + 1):
            return lo, hi
    raise ArithmeticError("Increase precision or the iteration limit.")


def ratio(x: tuple[F, F], y: tuple[F, F]) -> tuple[F, F]:
    return x[0] / y[1], x[1] / y[0]


SECOND = BEST[:-2] + (144, 96)


def uniform_error() -> int:
    """Prove 0 <= E[T_d] - E[T_1]/d < 6210 at r=.01 for all eight-vertex mixing cases."""
    a = F(9999, 10000)
    clean = F(99, 100) ** 160
    w = 1 + (1 - a**8) * 10 / clean
    rho = (1 - clean) / a**10
    tail = 10 / a**10 * rho**400 / (1 - rho)
    assert rho < 1 and tail < F(12, 10**38)
    assert 4000 / a**4000 < 5968 and w < F(104, 100)
    assert 1 + 4000 * w / a**4000 + 10**32 * tail < 6210
    return 6210


def screen(rows: list[Case], target: F) -> tuple[int, int, F]:
    """Certify a one-skill ceiling separating every candidate in rows from target."""
    # Leave room for the absolute d-skill error even at d=10,000.
    threshold = target * F(9999, 10000)
    assert threshold + 10_000 * uniform_error() < target
    detailed = 0
    largest = F(0)
    for case in rows:
        if case.depth is None:
            # There is a split with two closed classes, both of size at most six.
            ceiling = F(2 * 100**12)
            assert ceiling * 10_000 < target
            continue
        h, c = case.depth, case.count
        assert c is not None and h <= 10
        ceiling = coarse(8, h, c, 100)
        if ceiling >= threshold:
            detailed += 1
            _, ceiling = enclosure(case.graph, below=threshold)
        assert ceiling < threshold, case
        largest = max(largest, ceiling)
    return len(rows), detailed, largest / target


def certify() -> None:
    from collections import Counter

    from expansion import series
    from pedigrees import period, rename, reverse

    rows = list(census(8))
    assert sum(r.weight for r in rows) == 187_530_840 and len(rows) == 5055
    periods = Counter(period(row.graph) for row in rows)
    assert periods == {0: 231, 1: 4806, 2: 17, 4: 1}
    assert all((period(row.graph) == 1) == (row.depth is not None) for row in rows)
    print(
        "Connected",
        len(rows) - periods[0],
        "periods (0 if disconnected)",
        dict(sorted(periods.items())),
    )
    active = [r for r in rows if r.depth is not None]
    assert sum(r.weight for r in active) == 184_433_760 and len(active) == 4806
    paired = [r for r in rows if r.parts == (2, 2, 2, 2)]
    assert len(paired) == 25 and sum(r.depth is not None for r in paired) == 11
    winners = [
        BEST,
        SECOND,
        rename(reverse(BEST), (7, 5, 3, 1, 6, 4, 0, 2)),
        rename(reverse(SECOND), (0, 2, 5, 7, 3, 1, 6, 4)),
    ]
    assert len(set(winners)) == 4
    assert {r.graph for r in active if (r.count or 0) <= 3325} == set(winners)
    assert {r.graph for r in paired if r.count is not None and r.count <= 4323} == {
        COUPLES
    }
    assert cuts(COUPLES) == 4323 and cuts(circles((8,))) == comb(15, 8) == 6435
    assert all(mixing(g) == 4 and cuts(g) == 3325 for g in winners)
    assert all(
        r.count is None or r.count >= 3328 for r in rows if r.graph not in winners
    )
    assert mixing(COUPLES) == 3
    assert min(r.count or 10**9 for r in rows if r.depth == 3) == 3785
    assert min(r.count or 10**9 for r in rows if r.parts == (8,)) == 3331
    print("All pedigrees", len(rows), "mixing", len(active), "monogamous", len(paired))
    for g in winners + [COUPLES, circles((8,))]:
        print("Counts", g, mixing(g), cuts(g))
    a, b = series(BEST, 5), series(SECOND, 5)
    assert a == (3325, 37736, 205694, 664740, 1144717, -600131)
    assert a[:-1] == b[:-1] and b[-1] - a[-1] == 110
    print("Series", a, b)
    lo, hi = enclosure(BEST, digits=24)
    alt, ahi = enclosure(SECOND, digits=24)
    p, q = enclosure(COUPLES, digits=24)
    print("Integer enclosures of the one-skill means")
    for x, y in [(lo, hi), (alt, ahi), (p, q)]:
        print(x.numerator // x.denominator, y.numerator // y.denominator + 1)
    err = 10_000 * uniform_error()
    # Ratio intervals hold simultaneously for 1 through 10,000 skills.
    assert F(129520118870011, 10**14) < lo / (q + err)
    assert (hi + err) / p < F(129520118870012, 10**14)
    assert (
        8_354_809_690_000
        < (lo - ahi - err) / 10_000
        < (hi - alt + err) / 10_000
        < 8_354_809_720_000
    )
    for label, cases, mark in (
        ("Other arrangements", [r for r in rows if r.graph not in winners], alt),
        ("Other monogamous arrangements", [r for r in paired if r.graph != COUPLES], p),
    ):
        total, detailed, gap = screen(cases, mark)
        assert gap < F(9999, 10000), float(gap)
        print(
            label,
            total,
            "needing iteration",
            detailed,
            "relative upper bound",
            float(gap),
        )
    print("Exhaustive lifetime and tie-breaking checks passed.")


if __name__ == "__main__":
    certify()
