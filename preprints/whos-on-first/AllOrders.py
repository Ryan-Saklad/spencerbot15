"""Finite checks for the second request for a minor correction.

A coalition is a bit mask. Incidence vectors use one 16-bit lane per author.
The torus and all committees are checked at 1,024 names. The query examples
enumerate smaller permutation menus, independently of their realization.
"""

from collections.abc import Iterable
from itertools import combinations, permutations
from math import comb, factorial, lcm

B = 10
K = 1 << B
M = K // 2
R = 1 << (B // 2)
C = K // R
ALL = (1 << K) - 1
BIT = [1 << i for i in range(K)]
ONE = [1 << (16 * i) for i in range(K)]
ONES = sum(ONE)
L = lcm(*range(1, K))


def mask(names: Iterable[int]) -> int:
    return sum(BIT[i] for i in names)


def incidence(group: int) -> int:
    result = 0
    while group:
        low = group & -group
        result += ONE[low.bit_length() - 1]
        group ^= low
    return result


def shift(i: int, g: int) -> int:
    return ((i // C + g // C) % R) * C + (i + g) % C


def grid(j: int) -> int:
    return mask(i for i in range(K) if i // C in (0, j) or i % C in (0, 1))


def geometry() -> None:
    """Translation reduces all grid comparisons to one unshifted side."""
    grids = [grid(j) for j in range(1, B + 1)]
    assert R - 2 > 2 * B + 5
    for j, original in enumerate(grids):
        names = [i for i in range(K) if original & BIT[i]]
        for g in range(K):
            moved = mask(shift(i, g) for i in names)
            assert moved.bit_count() == len(names)
            for h, target in enumerate(grids):
                assert (moved & target).bit_count() >= 8
                if moved == target:
                    assert g == 0 and h == j
                else:
                    assert (moved & ~target).bit_count() >= R - 2


def matching(forbidden: list[int], names: list[int]) -> list[int]:
    """Match directly or reassign one earlier partner to a free name."""
    free = names.copy()
    chosen: list[int] = []
    for row in forbidden:
        pos = next((a for a, i in enumerate(free) if not row & BIT[i]), None)
        if pos is not None:
            chosen.append(free.pop(pos))
        else:
            spare = free.pop()
            a = next(
                a
                for a, i in enumerate(chosen)
                if not row & BIT[i] and not forbidden[a] & BIT[spare]
            )
            chosen.append(chosen[a])
            chosen[a] = spare
    assert sorted(chosen) == names
    return chosen


def layer(j: int, baseline: list[int], opened: set[int]) -> int:
    core = grid(j)
    p = core
    for parity in (0, 1):
        extra = [i for i in range(parity, K, 2) if not core & BIT[i]]
        p |= mask(extra[: j - 1])
    inside = [i for i in range(K) if p & BIT[i]]
    outside = [i for i in range(K) if not p & BIT[i]]
    n = len(inside)
    r = n + 1
    assert n == 2 * R + 2 * C - 4 + 2 * (j - 1) and 3 * r < K - 1
    w = (K - 1) * comb(K - 2, r - 1)
    assert L % w == 0
    unit = L // w
    # Author zero gets the largest word. Position indices start at zero.
    ones = [i for i in range(K) if not i & (1 << (B - j))]
    assert len(ones) == M
    bundles = {i: [(1, p | BIT[i])] for i in outside}
    x, y, z, t = outside[:4]
    for a, i in enumerate(inside):
        u, v = inside[(a + 1) % n], inside[(a + 2) % n]
        bundles[i] = [
            (1, (p ^ BIT[u]) | mask([x, y])),
            (1, (p ^ BIT[v]) | mask([z, t])),
            (-1, (p ^ mask([i, u, v])) | mask([x, y, z, t])),
        ]

    small: set[int] = set()
    committee = incidence(p)
    # In every bundle the signed incidence identity holds coordinatewise.
    # A negative term is implemented by the complement, which negates
    # the centered vector. A standard one reverses every sign in its bundle.
    for i, terms in bundles.items():
        assert sum(sign for sign, _ in terms) == 1
        direction = -1 if i in ones else 1
        signed = 0
        centered = 0
        for sign, group in terms:
            assert group.bit_count() == r and group not in small
            assert (core & ~group).bit_count() <= 3
            assert (group & ~core).bit_count() <= 2 * B + 2
            small.add(group)
            vector = incidence(group)
            signed += sign * vector
            if sign * direction < 0:
                group ^= ALL
                vector = ONES - vector
            assert group not in opened
            opened.add(group)
            centered += K * vector - group.bit_count() * ONES
        assert signed == committee + ONE[i]
        assert centered == direction * (K * (committee + ONE[i]) - r * ONES)
    assert len(small) == K + 2 * n

    odd = list(range(1, K, 2))
    translated = [mask(shift(i, g) for i in inside) for g in odd]
    cover = sum(incidence(a) for a in translated)
    assert len(set(translated)) == M and cover == (n // 2) * ONES
    assert M - n > n // 2
    assigned = matching(translated, ones)
    permanent: set[int] = set()
    counts = [0] * K
    for g, a, i in zip(odd, translated, assigned, strict=True):
        assert not a & BIT[i]
        inverse = (-(g // C)) % R * C + (-g) % C
        before = shift(i, inverse)
        assert shift(before, g) == i and p | BIT[before] in small
        win = a | BIT[i]
        assert win not in small and win not in permanent and win not in opened
        permanent.add(win)
        for h in range(K):
            if win & BIT[h]:
                counts[h] += 1
    for i, count in enumerate(counts):
        gain = K * count - M * r
        assert gain == (M if i in ones else -M)
        baseline[i] += unit * gain
    return unit


def query_examples() -> None:
    """Upper witnesses and adaptive lower witnesses on eight names."""
    names = tuple(range(8))
    shifts = {tuple(x ^ y for x in names) for y in names}
    for q in range(1, 8):
        menu = shifts.copy()
        ask = tuple(range(q))
        if q == 7:
            menu = set(permutations(names))
        elif q > 1:
            if q == 2:
                ask = (0, 2)
                pairs = [(0, 1), (2, 3)]
            else:
                pairs = list(combinations(range(q + 1), 2))
            for a, b in pairs:
                order = list(names)
                order[a], order[b] = b, a
                menu.add(tuple(order))
        assert len({tuple(p[i] for i in ask) for p in menu}) == len(menu)
        # Along the identity transcript, either question about i fixes i.
        # Every set of q-1 touched indices still allows another byline.
        for touched in combinations(names, q - 1):
            assert any(p != names and all(p[i] == i for i in touched) for p in menu)
        assert all({p[i] for p in menu} == set(names) for i in names)
        print(f"Eight names, {len(menu):5d} possible orders, optimal queries {q}.")


def errata() -> None:
    """One incorrect reply. Check the adaptive rule and fixed-list decoding."""
    n = 6
    total = 0
    archive: dict[tuple[int, ...], tuple[int, ...]] = {}
    for order in permutations(range(n)):
        inverse = tuple(order.index(i) for i in range(n))
        vector = order + inverse[:-1]
        for j in range(len(vector)):
            for label in range(n):
                reply = vector[:j] + (label,) + vector[j + 1 :]
                assert archive.setdefault(reply, order) == order
                if j >= n or label == vector[j]:
                    continue
                first = list(reply[:n])
                (double,) = (x for x in range(n) if first.count(x) == 2)
                (absent,) = (x for x in range(n) if x not in first)
                # The only possible error has been used before this question.
                correct = inverse[double]
                for i in range(n):
                    if first[i] == double and i != correct:
                        first[i] = absent
                assert tuple(first) == order
                total += 1
    assert len(archive) == factorial(n) * (1 + (2 * n - 1) * (n - 1))
    assert total == factorial(n) * n * (n - 1)
    print(f"Six names. Corrected {total} first-round errors.")
    print(f"Uniquely decoded {len(archive)} fixed-list reports with at most one error.")


def main() -> None:
    geometry()
    baseline = [L] * K  # Units of 1/(K L).
    opened: set[int] = set()
    weights = [layer(j, baseline, opened) for j in range(1, B + 1)]
    assert all(w > sum(weights[j + 1 :]) for j, w in enumerate(weights))
    assert sum(baseline) == K * L and min(baseline) > 0
    assert all(baseline[i] > baseline[i + 1] for i in range(K - 1))
    assert len(opened) == K * B + B * (4 * R + 4 * C + 2 * B - 10) == 12900
    assert (factorial(K) - 1).bit_length() + 1 == 8771
    print("All 10240 signed bundles and 5120 permanent wins checked.")
    print("1024 distinct standard shares sum to one. Bounds: 8771 to 12900.")
    query_examples()
    errata()


if __name__ == "__main__":
    main()
