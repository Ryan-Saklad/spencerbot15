"""Exhaust the first mailbag for small permutation desks and audit follow-up distances."""

from itertools import combinations, combinations_with_replacement, permutations, product

type Order = tuple[int, ...]
type Candidate = tuple[Order, int]


def audit(n: int, e: int, r: int) -> tuple[int, int, int]:
    """Relabel the true order to identity. The first list asks only positions."""
    first = tuple(range(n)) * (r // 2) + tuple(range(n - 1)) * (r % 2)
    d = 2 * e + 1 - r
    menu = [(p, tuple(p[i] for i in first)) for p in permutations(range(n))]
    alternatives = [tuple(a for a in range(n) if a != i) for i in first]
    cases = ambiguous = four = 0
    for t in range(e + 1):
        worst = 0
        for changed in combinations(range(len(first)), t):
            for answers in product(*(alternatives[i] for i in changed)):
                transcript = list(first)
                for i, a in zip(changed, answers, strict=True):
                    transcript[i] = a
                cases += 1
                live: list[Candidate] = []
                for p, word in menu:
                    c = 0
                    for i, a in enumerate(word):
                        if a != transcript[i]:
                            c += 1
                            if c > e:
                                break
                    if c <= e:
                        live.append((p, c))
                assert live and live[0][1] == t
                if len(live) == 1:
                    continue
                ambiguous += 1
                assert t >= r - e
                requirements = [
                    (p, q, 2 * e + 1 - a - b)
                    for (p, a), (q, b) in combinations(live, 2)
                ]
                worst = max(worst, *(h for _, _, h in requirements))
                assert all(0 < h <= d for _, _, h in requirements)
                collisions = [
                    [h for p, q, h in requirements if p[i] == q[i]] for i in range(n)
                ]
                if any(not row for row in collisions):
                    continue
                assert len(live) == 4
                four += 1
                assert sorted(map(len, collisions)) == [1, 1, 2] + [6] * (n - 3)
                i, j = [i for i, row in enumerate(collisions) if len(row) == 1]
                first_quota = d - collisions[i][0]
                assert 0 <= first_quota <= d
                for p, q, h in requirements:
                    assert first_quota * (p[i] != q[i]) + (d - first_quota) * (
                        p[j] != q[j]
                    ) >= h
        assert worst == (d if t >= r - e else 0)
    return cases, ambiguous, four


def special(scale: int, skew: int) -> tuple[int, int]:
    """Find the minimum second lists by enumerating multisets in both models."""
    e = 4 * scale - 1
    rows = [(1,) * (scale + skew) + (2,) * (scale - skew), (3,) * (2 * scale), (3,) * (2 * scale)]
    live: list[Candidate] = []
    for p in permutations((1, 2, 3)):
        c = sum(a != p[i] for i, row in enumerate(rows) for a in row)
        if c <= e:
            live.append((p + tuple(p.index(i) for i in (1, 2, 3)), c))
    assert len(live) == 4
    assert sorted(c for _, c in live) == [3 * scale - skew] * 2 + [3 * scale + skew] * 2
    pairs = [
        (p, q, 2 * e + 1 - a - b) for (p, a), (q, b) in combinations(live, 2)
    ]

    def minimum(limit: int) -> int:
        for count in range(e + 1):
            for follow in combinations_with_replacement(range(limit), count):
                if all(sum(p[i] != q[i] for i in follow) >= h for p, q, h in pairs):
                    return count
        raise AssertionError("follow-up not found")

    result = minimum(3), minimum(6)
    h = 2 * scale - 1
    assert result == (3 * scale + skew - 1, max(h + 2 * skew, (4 * h + 2) // 3))
    return result


def main() -> None:
    print("k  max_e  first_mailbags  ambiguous  four_way_exception")
    for n, last in [(2, 5), (3, 4), (4, 3), (5, 2)]:
        totals = [0, 0, 0]
        for e in range(last + 1):
            for r in range(e + 1, 2 * e + 2):
                for i, count in enumerate(audit(n, e, r)):
                    totals[i] += count
        print(n, last, *totals)
    print("scale  skew  position_only  both_directions")
    for scale in range(1, 5):
        for skew in range(scale):
            print(scale, skew, *special(scale, skew))
    for skew in (1, 2):
        scale = 3 * skew + 2
        pos, both = special(scale, skew)
        assert pos * 4 == both * 5
        print(scale, skew, pos, both)


if __name__ == "__main__":
    main()
