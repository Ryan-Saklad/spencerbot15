"""Optimize over all adaptive trees by flows on partial assignments.

Each variable is a probability of taking an action, conditional on the
input extending a state. Both children inherit the same query flow.
Unused incoming flow means answer immediately. Refusal, query and
deviation variables have separate tags. No symmetry is imposed.
"""

from fractions import Fraction as Q
from itertools import product

from Panels import Sparse, simplex

type Record = tuple[int, ...]


def check(m: int, budget: Q, eps: Q, delta: Q, early: bool) -> None:
    # occupancy of all partial assignments. Stop and accept is unused mass.
    r = range(m)
    states = list(product((-1, 0, 1), repeat=m))

    def direct(x: Record) -> int:
        return (m - sum(x)) % 2

    xs = list(product((0, 1), repeat=m))
    var: dict[tuple[object, ...], int] = {}

    def ix(t: tuple[object, ...]) -> int:
        return var.setdefault(t, len(var))

    cons: list[tuple[Sparse, Q]] = []
    cost: Sparse = {}
    stop: Sparse = {}
    harm: Sparse = {}
    for s in states:
        u = s.count(-1)
        w = Q(1, 2 ** (m - u))
        rhs = Q(u == m)
        row = {ix(("R", s)): Q(1)}
        if early and u == 0:
            cons.append(({ix(("R", s)): Q(1)}, Q(0)))
        for i in r:
            if s[i] == -1:
                row[ix((i, s))] = Q(1)
                cost[ix((i, s))] = w
            else:
                row[ix((i, s[:i] + (-1,) + s[i + 1 :]))] = Q(-1)
        cons.append((row, rhs))
        stop[ix(("R", s))] = w
        # The fresh answer fixes half of the prospective failures.
        harm[ix(("R", s))] = Q(
            sum(not direct(x) and all(s[j] in (-1, x[j]) for j in r) for x in xs),
            2 ** (m + 1),
        )
    cons.extend([(cost, budget), (harm, eps)])
    # Bound each marginal by the sum of absolute changes in its cell
    # masses for a correct delivered answer. The failure masses cancel.
    for i in r:
        d: Sparse = {}
        for val in product((0, 1), repeat=m - 1):
            row = {}
            for s in states:
                change = Q(0)
                for xi in (0, 1):
                    x = val[:i] + (xi,) + val[i:]
                    if all(s[j] in (-1, x[j]) for j in r):
                        change += Q(1 - 2 * direct(x), 2 ** (m + 1))
                if change:
                    row[ix(("R", s))] = change
            a = ix(("dev", i, val))
            d[a] = Q(1)
            for sign in [1, -1]:
                bound = {j: sign * y for j, y in row.items()}
                bound[a] = Q(-1)
                cons.append((bound, Q(0)))
        cons.append((d, delta))
    optimum = simplex(stop, len(var), cons)
    formula = (
        min(Q(1), 4 * eps)
        if early
        else min(
            Q(1), Q(1, 2) + 2 * eps, 4 * eps + budget / (2 * m), 4 * eps + 2 * delta
        )
    )
    assert optimum == formula, (optimum, formula, m, budget, eps, delta, early)


def main() -> None:
    n = 0
    for m, eps, delta, rho, early in product(
        range(1, 4),
        [Q(0), Q(1, 32), Q(1, 6), Q(1, 4)],
        [Q(0), Q(1, 20), Q(1, 8), Q(1, 4)],
        [Q(0), Q(1, 5), Q(1, 2), Q(1)],
        (False, True),
    ):
        check(m, m * rho, eps, delta, early)
        n += 1
    print("Adaptive decision-tree LPs checked exactly", n)


if __name__ == "__main__":
    main()
