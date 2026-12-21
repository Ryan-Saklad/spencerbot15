"""Solve the two conditional moment programs without adjacent-pair assumptions.

A vertex projection gives a cloud of (last moment, probability of all passes).
Intersect ALL its chords with the required slice. The slow comparison tries
every exposed coordinate of either conditional cloud. No floating point LP.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb

from Moments import certify, interpolate, solve

type Point = tuple[Q, Q]
type Cloud = tuple[Point, ...]


@cache
def vertices(m: int, k: int, p: Q) -> Cloud:
    """Fix only moments 0 to k-1. Every extreme measure uses <= k grid sites."""
    dist = [comb(m, j) * p**j * (1 - p) ** (m - j) for j in range(m + 1)]
    cloud: set[Point] = set()
    for nodes in combinations(range(m + 1), k):
        cols = [interpolate(nodes, j) for j in range(m + 1)]
        weights = [
            sum((u * v for u, v in zip(dist, col, strict=True)), Q(0))
            for col in zip(*cols, strict=True)
        ]
        if min(weights) < 0:
            continue
        moments = tuple(
            sum(
                (weight * comb(x, i) for weight, x in zip(weights, nodes, strict=True)),
                Q(0),
            )
            / comb(m, i)
            for i in range(k + 1)
        )
        assert moments[:-1] == tuple(p**i for i in range(k))
        cloud.add((moments[k], weights[-1] if nodes[-1] == m else Q(0)))
    return tuple(sorted(cloud))


@cache
def cut(pts: Cloud, t: Q) -> tuple[Q, Q]:
    vals = [b for a, b in pts if a == t]
    for (x, y), (z, w) in combinations(pts, 2):
        if x < t < z:
            vals.append(((z - t) * y + (t - x) * w) / (z - x))
    return min(vals), max(vals)


def test(m: int, k: int, p: Q, beta: Q) -> tuple[Q, Q, Q, Q, Q]:
    pts = vertices(m, k, p)
    low, high = pts[0][0], pts[-1][0]
    # Formula from the manuscript.
    t0 = min(high, (p**k - beta * low) / (1 - beta))
    t1 = (p**k - (1 - beta) * t0) / beta
    u0 = cut(pts, t0)[1]
    l1 = cut(pts, t1)[0]
    # Alternative optimization, no monotonicity assumption. At most one cloud
    # may lie in the interior of an edge at a vertex of the joint slice.
    trial = []
    for x, y in pts:
        t = (p**k - (1 - beta) * x) / beta
        if low <= t <= high:
            trial.append(y - cut(pts, t)[0])
        t = (p**k - beta * x) / (1 - beta)
        if low <= t <= high:
            trial.append(cut(pts, t)[1] - y)
    assert max(trial) == u0 - l1
    answer = beta * (1 - beta) * (u0 - l1)
    if p + beta == 1:
        n = m + 1
        a, w = solve(n, k, p)
        top, neighbor, delta = certify(n, k, p, a, w)
        assert delta == answer
        assert top == (1 - beta) * u0 and neighbor == l1
    return t0, t1, u0, l1, answer


def main() -> None:
    count = 0
    paired = 0
    for m in range(1, 9):
        for k in range(1, m + 1):
            for p in (Q(1, 7), Q(1, 3), Q(1, 2), Q(2, 3), Q(4, 5), Q(9, 10)):
                for beta in sorted({1 - p, p, Q(1, 2), Q(2, 5), Q(6, 7)}):
                    test(m, k, p, beta)
                    count += 1
                    paired += int(beta == 1 - p)
    print("Conditional LP checks", count)
    print("Independent checks of the one-neighbor formula", paired)
    for m, k, p, beta in [
        (5, 3, Q(2, 3), Q(1, 2)),
        (6, 3, Q(1, 2), Q(4, 5)),
        (9, 4, Q(9, 10), Q(9, 10)),
        (9, 4, Q(9, 10), Q(1, 10)),
    ]:
        t0, t1, u0, l1, answer = test(m, k, p, beta)
        print(
            f"m={m} k={k} p={p} beta={beta} t0={t0} t1={t1} U={u0} L={l1} gain={answer}"
        )


if __name__ == "__main__":
    main()
