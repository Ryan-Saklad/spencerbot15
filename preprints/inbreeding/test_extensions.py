"""Independent small-population checks for the two generalizations in Appendices B and C."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import factorial, prod

from pedigrees import Graph, period


def risk(g: Graph, b: int, q: int) -> int:
    """Numerator of one-skill loss at generation three, denominator q^(3*b*m), r=1/q."""
    m = len(g)
    p = q**b - 1
    fail = [q**b + p * q ** (b - i) for i in range(b + 1)]
    return sum(
        p ** s.bit_count() * prod(fail[(s & e).bit_count()] for e in g)
        for s in range(1 << m)
    )


def test_six_parents_in_threes() -> None:
    """Exhaust the assignments of six children to triples, without using the graph census."""
    m, b = 6, 3
    choices = [sum(1 << i for i in s) for s in combinations(range(m), b)]
    closed = (7, 7, 7, 56, 56, 56)
    benchmarks = {q: risk(closed, b, q) for q in (2, 5)}
    total = tallest = 0
    for g in combinations_with_replacement(choices, m):
        if any(sum((s >> i) & 1 for s in g) != b for i in range(m)):
            continue
        weight = factorial(m) // prod(factorial(x) for x in Counter(g).values())
        total += weight
        households = len(set(g)) == 2
        if households:
            tallest += weight
        for q, bound in benchmarks.items():
            value = risk(g, b, q)
            assert value <= bound and (value == bound) == households
    assert (total, tallest) == (297_200, 200)


def test_period() -> None:
    assert period((3, 3, 12, 12)) == 0
    assert period((3, 12, 3, 12)) == 1
    assert period((12, 12, 3, 3)) == 2
    assert period((12, 12, 48, 48, 192, 192, 3, 3)) == 4


def channels(g: Graph) -> list[Counter[tuple[int, int]]]:
    """For each cohort and exact mask of omitted edges, count failures and next carriers."""
    edges = [
        (1 << i, 1 << j)
        for j, mask in enumerate(g)
        for i in range(len(g))
        if (1 << i) & mask
    ]
    effects: list[Counter[tuple[int, int]]] = [Counter() for _ in range(1 << len(g))]
    for s in range(1, len(effects)):
        for omissions in range(1 << len(edges)):
            nxt = 0
            for j, (u, v) in enumerate(edges):
                if u & s and not (1 << j) & omissions:
                    nxt |= v
            effects[s][omissions.bit_count(), nxt] += 1
    return effects


def first_losses(g: Graph, rates: list[int]) -> list[int]:
    """Leading probability coefficients under omission probabilities rates[t]*z.

    Enumerate edge masks. A path with exactly k omissions has weight equal
    to the product of the rates on its omitted edges at order z^k.
    """
    degree = sum(e.bit_count() for e in g)
    effects = channels(g)
    live = Counter({(0, (1 << len(g)) - 1): 1})
    hazards = []
    for a in rates:
        updated: Counter[tuple[int, int]] = Counter()
        for (count, state), w in live.items():
            for (j, target), mult in effects[state].items():
                if j + count <= degree:
                    updated[j + count, target] += w * mult * a**j
        assert all(updated[i, 0] == 0 for i in range(degree))
        hazards.append(updated.pop((degree, 0), 0))
        live = updated
    return hazards


def test_oscillating_transmission() -> None:
    """Direct edge counts versus the short cut histories for every ending time."""
    for a in [[1] * 25, [4, 1, 3, 8, 2] * 5, [0, 1, 0, 7, 0, 0, 7] * 3]:
        single = first_losses((3, 3), a)
        across = first_losses((3, 12, 3, 12), a)
        for i, z in enumerate(a):
            x = a[i - 2] if i >= 2 else 0
            y = a[i - 1] if i else 0
            assert single[i] == z**4 + 2 * y**2 * z**2
            # One intermediate cohort of size 1, 2 or 3. If two cohorts
            # intervene, their sizes are (2,1), (2,2), (3,1) or (3,2).
            assert across[i] == (
                z**8
                + 4 * y**6 * z**2
                + 6 * y**4 * z**4
                + 4 * y**2 * z**6
                + 4 * x**4 * y**2 * z**2
                + 2 * x**4 * z**4
                + 8 * x**2 * y**4 * z**2
                + 4 * x**2 * y**2 * z**4
            )
