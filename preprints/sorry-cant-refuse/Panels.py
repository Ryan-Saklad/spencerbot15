"""Compare the panel formula with the unrestricted direct LP over all strings.

Probabilities and objectives are rational. The LP has two independent
nonnegative measures on the cube. It never assumes parity signs, symmetric
coordinates, nested supports, a form for the optimal measure or a dual.
An additional decision tree search maximizes adaptive transcript TV.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, product
from typing import NamedTuple

type Vector = tuple[Q, ...]
type Sparse = dict[int, Q]


def simplex(cost: Sparse, n: int, constraints: list[tuple[Sparse, Q]]) -> Q:
    """Maximize cost * x subject to Ax <= b, x >= 0 with b >= 0.

    Dictionary row i means basic_i + sum(A_ij * x_j) = b_i.
    Cost row has constant minus current value. Bland's pivot rule.
    """
    rows = [r.copy() for r, _ in constraints] + [cost.copy()]
    rhs = [t for _, t in constraints] + [Q(0)]
    assert min(rhs) >= 0
    base = list(range(n, n + len(constraints)))
    while True:
        j = min((j for j, z in rows[-1].items() if z > 0), default=-1)
        if j < 0:
            assert min(rhs[:-1]) >= 0
            return -rhs[-1]
        h = min(
            (i for i in range(len(base)) if rows[i].get(j, Q(0)) > 0),
            key=lambda i: (rhs[i] / rows[i][j], base[i]),
        )
        pivot = rows[h].pop(j)
        rows[h][base[h]] = Q(1)
        rows[h] = {k: v / pivot for k, v in rows[h].items()}
        base[h] = j
        rhs[h] /= pivot
        for i, row in enumerate(rows):
            if j not in row:
                continue
            a = row.pop(j)
            rhs[i] -= a * rhs[h]
            for k, v in rows[h].items():
                val = row.get(k, Q(0)) - a * v
                if val:
                    row[k] = val
                else:
                    row.pop(k, None)


def program(p: Vector) -> Q:
    m = len(p)
    n = 1 << m
    # mu0 and mu1 each have mass <=1, and the same mass. A common
    # missing mass can be added to both without changing objective or TV.
    mass0 = {i: Q(1) for i in range(n)}
    mass1 = {n + i: Q(1) for i in range(n)}
    balance = {i: Q(1 if i < n else -1) for i in range(2 * n)}
    cons = [
        (mass0, Q(1)),
        (mass1, Q(1)),
        (balance, Q(0)),
        ({i: -u for i, u in balance.items()}, Q(0)),
    ]
    e = 2 * n
    for i, pi in enumerate(p):
        bucket: Sparse = {}
        for x in range(n):
            if x >> i & 1:
                continue
            y = x + (1 << i)
            # Minimum bucket mass is the sum of positive edge sums.
            # This is half the L1 distance, since the total is zero.
            cons.append(
                ({x: Q(1), y: Q(1), x + n: Q(-1), y + n: Q(-1), e: Q(-1)}, Q(0))
            )
            bucket[e] = Q(1)
            e += 1
        cons.append((bucket, 1 - pi))
    return simplex({0: Q(1), n: Q(-1)}, e, cons)


def bound(p: Vector) -> Q:
    m = len(p)
    assert list(p) == sorted(p, reverse=True) and m >= 2
    cost = [Q(1)]
    d = tuple(1 - x for x in p)
    for k in range(2, m + 1):
        value = Q(1, 2 ** (m - 1))
        value += (1 - Q(1, 2 ** (k - 1))) * sum(d[:k]) / (k - 1)
        for i in range(k, m):
            value += d[i] / (1 << i)
        cost.append(value)
    return min(cost)


class Mixture(NamedTuple):
    cutoff: Q
    parts: list[tuple[int, Q]]
    signed: Vector


def construct(p: Vector) -> Mixture:
    m = len(p)
    a = max(Q(0), max((sum(p[:k], Q(0)) - 1) / (k - 1) for k in range(2, m + 1)))
    components = [(1 << i, max(Q(0), x - a)) for i, x in enumerate(p)]
    if sum(p) < 1:
        components.append((1, 1 - sum(p, Q(0))))
    prev = a
    for j in range(1, m + 1):
        nxt = min(a, p[j] if j < m else Q(0))
        components.append(((1 << j) - 1, prev - nxt))
        prev = nxt
    assert all(z >= 0 for _, z in components) and sum(z for _, z in components) == 1
    v = [Q(0)] * (1 << m)
    for mask, x in components:
        if not x:
            continue
        assert mask
        mass = x / (1 << (mask.bit_count() - 1))
        for j in range(1 << m):
            if j & ~mask == 0:
                v[j] += mass if j.bit_count() % 2 == 0 else -mass
    assert sum(v) == 0 and sum(abs(x) for x in v) == 2
    return Mixture(a, components, tuple(v))


def transcript(v: Vector) -> tuple[Vector, Vector]:
    """Normalized TV, maximizing over all allowed adaptive trees.

    Reading the protected bit first is free here. Each protected value can
    choose a distinct tree. Their signed laws have opposite signs, hence
    identical maximal L1 separation. A path omitting the protected bit
    contributes nothing.
    """
    m = len(v).bit_length() - 1
    full = (1 << m) - 1

    @cache
    def weight(read: int, ans: int) -> Q:
        if read == full:
            return v[ans]
        i = (full - read) & (read - full)
        return weight(read + i, ans) + weight(read + i, ans + i)

    @cache
    def best(read: int, ans: int, limit: int, leave: int) -> Q:
        if read.bit_count() == limit:
            return abs(weight(read, ans))
        return max(
            best(read | i, ans, limit, leave) + best(read | i, ans | i, limit, leave)
            for i in (1 << j for j in range(m))
            if not read & i and (leave & ~(read | i))
        )

    menus = tuple(best(0, 0, m - 1, allowed) / 2 for allowed in range(1, 1 << m))
    horizons = tuple(best(0, 0, r, full) / 2 for r in range(m))
    return menus, horizons


def audit(p: Vector, solve: bool = True) -> tuple[int, int]:
    assert max(p) <= 1 and min(p) >= 0
    opt = bound(p)
    if solve:
        assert program(p) == opt, p
    mix = construct(p)
    assert mix.signed[0] == opt
    menus, horizons = transcript(mix.signed)
    for mask, observed in enumerate(menus, 1):
        cap = 1 - min(x for i, x in enumerate(p) if mask >> i & 1)
        assert observed <= cap and (sum(p) < 1 or observed == cap)
    for r, val in enumerate(horizons):
        subset = (1 << r) - 1
        best_fixed = sum((z for mask, z in mix.parts if not mask & ~subset), Q(0))
        assert val == best_fixed
    return len(menus), len(horizons)


def main() -> None:
    n = menus = horizons = 0
    for m, steps in [(2, 10), (3, 6), (4, 4), (5, 2)]:
        grid = [Q(i, steps) for i in range(steps, -1, -1)]
        for p in combinations_with_replacement(grid, m):
            a, b = audit(p)
            n += 1
            menus += a
            horizons += b
    print("Unrestricted exact LP comparisons", n)
    for m, pat in product((6, 7), range(4)):
        p = tuple(
            sorted((Q((17 * i + 5 * pat + 3) % 29, 28) for i in range(m)), reverse=True)
        )
        a, b = audit(p, False)
        menus += a
        horizons += b
    print("Adaptive omission menus", menus, "adaptive depth limits", horizons)
    print(
        "Three audit strengths 1, 1/2, 1/4. Gain", bound((Q(1), Q(1, 2), Q(1, 4))) / 4
    )
    p0 = (Q(1),) * 20 + (Q(0),) * 20
    p1 = (Q(1, 2),) * 40
    print("Forty columns. Concentrated", bound(p0) / 4, "equal", bound(p1) / 4)
    assert bound(p1) > 250000 * bound(p0)


if __name__ == "__main__":
    main()
