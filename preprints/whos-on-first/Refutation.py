"""Exhaustive audit of two forms with five agreements and one three-cycle."""

from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial, perm

K = 8
P = 4
COMMON = P + 1
T = P - 1
LABELS = tuple(range(K))
type Order = tuple[int, ...]


def replies(i: int, j: int) -> int:
    other = i if i < COMMON else COMMON + (i - COMMON + 1) % T
    return int(j == i) + int(j == other)


def confirmed(row: Order) -> int:
    return sum(replies(i, x) for i, x in enumerate(row))


def feasible_certificates() -> set[tuple[Order, Order]]:
    """A certificate survives iff every completion has fewer than three points."""
    keys = list(combinations(LABELS, T))
    candidates = {(j, ans) for j in keys for ans in permutations(LABELS, T)}
    for truth in permutations(LABELS):
        if confirmed(truth) < 3:
            continue
        for inds in keys:
            candidates.discard((inds, tuple(truth[i] for i in inds)))
    return candidates


def paths(row: Order) -> int:
    todo = set(range(COMMON))
    sources = todo - set(row[:COMMON])
    c = z = 0
    while todo:
        start = next(iter(sources)) if sources else min(todo)
        sources.discard(start)
        i = start
        n = 0
        while i in todo:
            todo.remove(i)
            n += 1
            i = row[i]
        if i == start:
            if n % 2:
                return 0
            z += 1
        c += n // 2
    return (2 << z) if c == 2 else 0


def count(row: Order, good: set[tuple[Order, Order]]) -> int:
    return sum(
        (ix, tuple(row[i] for i in ix)) in good for ix in combinations(LABELS, T)
    )


def greedy(row: Order, good: set[tuple[Order, Order]]) -> int:
    wins = 0
    for priority in permutations(range(COMMON)):
        queried = []
        skip = set()
        for i in priority:
            if i not in skip:
                queried.append(i)
                skip.add(row[i])
                if len(queried) == T:
                    break
        ix = tuple(sorted(queried))
        wins += int((ix, tuple(row[i] for i in ix)) in good)
    return wins


def main() -> None:
    good = feasible_certificates()
    assert len(good) == 2 * comb(T, 2) * comb(COMMON, 2) * factorial(T)
    audits = Counter[int]()
    total_false = Counter[int]()
    lowest = factorial(COMMON)
    checked: set[Order] = set()
    for row in permutations(LABELS):
        wins = count(row, good)
        assert wins == paths(row)
        audits[wins] += 1
        if confirmed(row) == 0:
            total_false[wins] += 1
        template = tuple(min(x, COMMON) for x in row[:COMMON])
        if wins and template not in checked:
            checked.add(template)
            lowest = min(lowest, greedy(row, good))
    assert sum(audits.values()) == factorial(K)
    assert set(total_false) == set(audits) == {0, 2, 4, 8}
    assert 4 * lowest == factorial(COMMON)
    assert 8 * 10**308 < 179 * comb(1024, 511)
    print(
        f"All {comb(K, T) * perm(K, T):,} signed partial records. {len(good)} refutations."
    )
    print("Successful position sets | orders | all original replies false")
    for i in sorted(audits):
        print(i, audits[i], total_false[i])
    print(
        f"Every priority order on {len(checked)} eligible arrow patterns. Minimum {lowest}/{factorial(COMMON)}."
    )
    print("Uniform 511-position success strictly below 1.79 x 10^-306.")


if __name__ == "__main__":
    main()
