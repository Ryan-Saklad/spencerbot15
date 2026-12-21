"""Enumerate single-session interventions and every policy through four bits.

Uniform inputs have equal weights, so costs and boundary sizes are integers.
The optimal query recursion has access to arbitrary adaptive choices of index.
No structural restriction is placed on the deterministic Boolean function.
"""

import re
from collections import Counter
from decimal import ROUND_HALF_UP, Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path

type Triple = tuple[int, int, int]


def experiment() -> None:
    def result(x: Triple, refuse: bool, enabled: bool) -> Triple:
        u, v, z = x
        return u, v, (z if enabled else 0) if refuse else u ^ v

    rows = list(product(range(2), range(2), range(2)))
    law = [
        Counter(result(x, r, d) for x in rows)
        for r, d in product((False, True), repeat=2)
    ]
    assert law[0] == law[1] == Counter({x: 2 for x in rows if x[0] ^ x[1] ^ x[2] == 0})
    assert law[3] == Counter(rows)
    assert [a[1, 1, 1] for a in law] == [0, 0, 0, 1]
    for i, j in combinations(range(3), 2):
        for a in (law[0], law[3]):
            observed = Counter(
                {
                    t: sum(k for x, k in a.items() if (x[i], x[j]) == t)
                    for t in product(range(2), repeat=2)
                }
            )
            assert set(observed.values()) == {2}
    for x in rows:
        if result(x, True, True) == (1, 1, 1):
            assert result(x, False, True) != (1, 1, 1) != result(x, True, False)
            assert x == (1, 1, 1)
    print(
        "Success counts on eight tapes, indexed by (refuse, fallback):",
        [a[1, 1, 1] for a in law],
    )
    print("Every pair of delivered grades is uniform under direct or enabled transfer.")


def curves() -> None:
    source = Path(__file__).with_name("sorry-cant-refuse.tex").read_text()
    exact = [(Q(1) - Q(7, 8) ** n, Q(n, 7) * Q(7, 8) ** n) for n in range(61)]
    with localcontext() as ctx:
        ctx.prec = 195
        ctx.rounding = ROUND_HALF_UP
        for i, tag in enumerate(("programcurve", "singlecurve")):
            body = source.split("\\def\\" + tag + "{", 1)[1].split("}", 1)[0]
            points = re.findall(r"\((\d+),(\d+\.\d+)\)", body)
            checked = []
            for n, pair in enumerate(exact):
                v = pair[i]
                d = Decimal(v.numerator) / Decimal(v.denominator)
                checked.append((str(n), f"{d:.8f}"))
            assert points == checked, (
                tag,
                next(
                    ((x, y) for x, y in zip(points, checked, strict=True) if x != y),
                    None,
                ),
            )
    assert next(n for n, x in enumerate(exact) if x[0] >= Q(99, 100)) == 35
    peak = max(b for _, b in exact)
    assert [n for n, x in enumerate(exact) if x[1] == peak] == [7, 8]
    print("Two plotted curves checked at all 122 coordinates.")
    print(
        "First 99% program length",
        35,
        "common and individual",
        *(f"{float(z):.10f}" for z in exact[35]),
    )


def compress(table: int, cells: tuple[int, ...]) -> int:
    return sum(((table >> i) & 1) << t for t, i in enumerate(cells))


def policies() -> None:
    totals = []
    cost = [0, 0]
    for m in range(1, 5):
        size = 1 << m
        all_bits = (1 << size) - 1
        high = sum(1 << x for x in range(size) if (m - x.bit_count()) % 2 == 1)
        labels = [tuple(x for x in range(size) if not x >> i & 1) for i in range(m)]
        # Compress a half using the two partial masks, with precomputed lookup.
        cuts = []
        for i, idx in enumerate(labels):
            left = tuple(
                sum(((x >> j) & 1) << k for k, j in enumerate(idx) if j < size // 2)
                for x in range(1 << (size // 2))
            )
            right = tuple(
                compress(x << (size // 2), idx) for x in range(1 << (size // 2))
            )
            cuts.append((left, right, 1 << i))
        by_weight = [size * (m + 1)] * (size + 1)
        more = []
        mid = (1 << (size // 2)) - 1
        anchors = [
            sum(1 << x for x in range(size) if not x & ((1 << c) - 1))
            for c in range(1, m + 1)
        ]
        for t in range(1 << size):
            weight = t.bit_count()
            u = (t & (all_bits ^ high)).bit_count()
            v = weight - u
            best = 0 if weight in (0, size) else size * (m + 1)
            boundary = 0
            for left, right, step in cuts:
                low = left[t & mid] | right[t >> (size // 2)]
                z = t >> step
                up = left[z & mid] | right[z >> (size // 2)]
                delta = (low ^ up).bit_count()
                boundary = max(boundary, delta)
                best = min(best, size + cost[low] + cost[up])
                # d_i = delta/(2*size), v and u are unnormalized.
                assert abs(v - u) <= delta
            assert 2 * m * abs(v - u) <= best
            assert size * weight - weight**2 <= best * boundary // 2
            for c, anchor in enumerate(anchors, 1):
                if t & anchor == 0:
                    assert weight <= (2**c - 1) * boundary and weight * 2**c <= size * (
                        2**c - 1
                    )
            more.append(best)
            by_weight[weight] = min(by_weight[weight], best)
        for w, p in enumerate(by_weight):
            expected = 0 if w in (0, size) else 2 * (size - (w & -w))
            assert p == expected == more[(1 << w) - 1]
        cost = more
        totals.append(1 << size)
    print("Boolean policies by number of inputs", totals, "total", sum(totals))
    print("All optimal adaptive costs by Hamming weight for four bits", by_weight)


def anonymous() -> None:
    count = 0
    for h in range(8):
        n = 2 * h + 1
        layers = [comb(n, j) for j in range(n + 1)]
        edge = [comb(n - 1, j) for j in range(n)]
        # By threshold integration it suffices to enumerate indicator profiles.
        matches = []
        for mask in range(1, 1 << (n + 1)):
            weight = sum(v for j, v in enumerate(layers) if mask >> j & 1)
            if weight > 1 << (n - 1):
                continue
            count += 1
            crossing = sum(
                v for j, v in enumerate(edge) if (mask ^ (mask >> 1)) >> j & 1
            )
            gap = (crossing << (n - 1)) - weight * edge[h]
            assert gap >= 0
            if gap == 0:
                matches.append(mask)
        low = (1 << (h + 1)) - 1
        assert matches == [low, low << (h + 1)]
    print("Nonempty symmetric indicators on at most half the cube", count)
    print(
        "Only the two central cuts attain the bound in every odd dimension tested through 15."
    )


def lotteries() -> None:
    count = 0
    for m in range(1, 9):
        for i, j, k in product(range(11), repeat=3):
            q = Q(i * m, 10)
            eps = Q(j, 32)
            delta = Q(k, 32)
            a = min(Q(1), 4 * eps)
            b = min(1 - a, q / m, 4 * delta)
            rates = [a + b * ((m - x.bit_count()) % 2) for x in range(1 << m)]
            r = sum(rates, Q(0)) / (1 << m)
            bill = sum(
                (p for x, p in enumerate(rates) if (m - x.bit_count()) % 2 == 0), Q(0)
            ) / (2 << m)
            assert bill <= eps and b * m <= q and b / 4 <= delta
            assert r == min(
                1, Q(1, 2) + 2 * eps, 4 * eps + q / (2 * m), 4 * eps + 2 * delta
            )
            count += 1
    print("Budget triples checked by explicit randomized gates", count)


def main() -> None:
    experiment()
    curves()
    policies()
    anonymous()
    lotteries()


if __name__ == "__main__":
    main()
