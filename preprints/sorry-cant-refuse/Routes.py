"""Twelve parallel relays. Generate a Witt design and check the switch audit.

No reliance on a stored list of blocks. Also exercise the rank reduction on
all directed graphs on four labeled routes.
"""

from collections import Counter
from itertools import combinations, product
from math import comb

type Support = frozenset[int]


def witt() -> list[Support]:
    # The order-six symmetric conference matrix indexed by infinity,0,...,4
    def c(i: int, j: int) -> int:
        if i == j:
            return 0
        if not i or not j:
            return 1
        return 1 if (i - j) % 5 in (1, 4) else -1

    for i in range(6):
        for j in range(6):
            assert sum(c(i, k) * c(j, k) for k in range(6)) == 5 * (i == j)
    mult: Counter[Support] = Counter()
    for first in product(range(3), repeat=6):
        second = tuple(
            sum(x * c(i, j) for i, x in enumerate(first)) % 3 for j in range(6)
        )
        support = frozenset(i for i, x in enumerate(first + second) if x)
        if len(support) == 6:
            mult[support] += 1
    assert len(mult) == 132 and set(mult.values()) == {2}
    return sorted(mult, key=lambda s: tuple(sorted(s)))


def switch_audit(blocks: list[Support]) -> None:
    shadows = Counter(tuple(t) for s in blocks for t in combinations(sorted(s), 5))
    assert len(shadows) == comb(12, 5) == 792 and set(shadows.values()) == {1}
    assert max(comb(12, i - 1) // i for i in range(2, 13)) == 132
    # With one forced bit the quorum of five is never lost. The direct
    # verdict is z for both values of each route's potential outcome z.
    for block in blocks:
        for i, bit, z in product(range(12), range(2), range(2)):
            live = (block - {i}) | ({i} if bit else set())
            assert int(z and len(live & block) >= 5) == z
    sizes: Counter[int] = Counter()
    for s, t in product(blocks, repeat=2):
        if s == t:
            continue
        diff = t - s
        assert len(diff) >= 2
        sizes[len(diff)] += 1
        held = frozenset(sorted(diff)[:2])
        live = (t - held) | (s & held)
        assert len(live & t) == 4
    assert sum(sizes.values()) == 132 * 131
    print("Witt hexads", len(blocks), "shadows", len(shadows))
    print("Single-relay interventions", len(blocks) * 12 * 2 * 2)
    print(
        "Ordered switch witnesses",
        sum(sizes.values()),
        "difference sizes",
        sorted(sizes.items()),
    )
    print("Illustration", *(sorted(i + 1 for i in a) for a in blocks[:2]))


def rank_test() -> None:
    n = 4
    points = range(n)
    edges = [(i, j) for i in points for j in points if i != j]
    # Minimum directed all-one rectangle cover by exact dynamic programming.
    rects: set[int] = set()
    for side in product(range(3), repeat=n):
        x = sum(
            (1 << k) for k, (i, j) in enumerate(edges) if side[i] == 1 and side[j] == 2
        )
        if x:
            rects.add(x)
    cost: dict[int, tuple[int, ...]] = {0: ()}
    for graph in range(1, 1 << len(edges)):
        cov = min(((*cost[graph & ~r], r) for r in rects if r & graph == r), key=len)
        cost[graph] = cov
        ready: list[set[int]] = [set() for _ in points]
        needed: list[set[int]] = [set() for _ in points]
        for h, r in enumerate(cov):
            left = {i for k, (i, j) in enumerate(edges) if (r >> k) & 1}
            right = {j for k, (i, j) in enumerate(edges) if (r >> k) & 1}
            for i in points:
                if i not in left:
                    ready[i].add(h)
                if i in right:
                    needed[i].add(h)
        assert all(needed[i] <= ready[i] for i in points)
        assert (
            sum(1 << k for k, (i, j) in enumerate(edges) if needed[j] - ready[i])
            == graph
        )
    print(
        "Graphs by minimum number of interlocks",
        sorted(Counter(len(x) for x in cost.values()).items()),
    )


def main() -> None:
    blocks = witt()
    switch_audit(blocks)
    rank_test()


if __name__ == "__main__":
    main()
