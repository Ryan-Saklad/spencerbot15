"""The value of choosing last. Exact checks with no sampled probabilities.

Small records are enumerated as complete files including the protected
grade. The largest dimension is checked by induction on the levels, with
a rational certificate for the chance of continuing past each level.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache

type Block = tuple[int, int]  # mask of screens, payload bit
type Blocks = tuple[Block, ...]


def design(h: int) -> tuple[Blocks, int]:
    blocks = []
    s = 0
    for r in range(h, 0, -1):
        for _ in range(1 << r):
            blocks.append((((1 << r) - 1) << s, 1 << (s + r)))
            s += r + 1
    assert s == h << (h + 1)
    return tuple(blocks), 1 << s


def select(x: int, blocks: Blocks, reserve: int) -> tuple[int, int]:
    cost = 0
    for screens, payload in blocks:
        while screens:
            lowest = screens & -screens
            cost += 1
            if x & lowest:
                break
            screens -= lowest
        else:
            return payload, cost
    return reserve, cost


def audit(blocks: Blocks, reserve: int) -> tuple[Q, Q, Q, int]:
    """Compare the actual direct and independent tables, in half-record units."""
    m = reserve.bit_length()
    n = 1 << m
    omitted = []
    grades = []
    charge = 0
    for x in range(n):
        j, q = select(x, blocks, reserve)
        omitted.append(j)
        charge += q
        grades.append((x & ~j).bit_count() % 2)
    assert sum(grades) == n // 2 and grades[0] == 0
    # Every adaptive edge pairs the same transcript. Direct supplies a
    # deterministic protected answer, while referral splits that row.
    counts: Counter[tuple[int, int, int]] = Counter()
    for x, j in enumerate(omitted):
        assert omitted[x ^ j] == j
        counts[j, x & ~j, grades[x]] += 1
    assert len(counts) == n // 2 and set(counts.values()) == {2}
    # Sum |P-Q| over both answers for the n/2 adaptive transcripts.
    adaptive = Q(len(counts) * 4, 4 * n)
    # With uniform ordinary grades each fixed panel is a partition into
    # n/2 pairs. Only a constant direct answer on both records is detectable.
    fixed = []
    for i in range(m):
        bit = 1 << i
        constant = sum(
            1 for x, g in enumerate(grades) if not (x & bit) and g == grades[x ^ bit]
        )
        fixed.append(Q(constant, n))
    # Each screen has exactly the same discrepancy as its block's payload.
    freq = Counter(omitted)
    for tests, payload in blocks:
        for i in range(m):
            if (tests | payload) & (1 << i):
                assert fixed[i] == Q(freq[payload], 2 * n)
    assert fixed[-1] == Q(freq[reserve], 2 * n)
    return max(fixed), adaptive, Q(charge, n), n


def levels(h: int) -> tuple[int, Q, Q, int]:
    assert h >= 1
    # A failed level has probability (1-1/u)^u, u=2^r. Its inverse
    # exceeds the first two terms of (1+1/(u-1))^u, which exceed 2.
    reach = Q(1)
    count = 1
    bill = Q(0)
    maximum = Q(0)
    eligible = 0
    for r in range(h, 0, -1):
        u = 1 << r
        assert 1 + Q(u, u - 1) > 2
        if r <= 10:
            assert 2 * (u - 1) ** u < u**u
        # Upper bound by charging every one of these blocks at level entry.
        assert reach == Q(u, 1 << h)
        maximum = max(maximum, reach / u)
        eligible += u
        count += (r + 1) * u
        bill += reach * u * (2 - Q(2, u))
        reach /= 2
    # Equality in maximum is witnessed by the first payload.
    assert reach == maximum == Q(1, 1 << h)
    assert count == 1 + (h << (h + 1)) and eligible + 1 == (2 << h) - 1
    assert bill < Q(8, 3) * (1 << h)
    return count, maximum / 2, bill, eligible + 1


def small_optima() -> None:
    """Every balanced protected function through four ordinary bits.

    Optimize the advantage minus the charge at unit price D over all trees.
    A node can select any unread grade right now or reveal one and recurse.
    On uniform files with deterministic protected predictions, uniform
    averaging over compatible records is already exact.
    """
    from itertools import combinations

    def solve(m: int, bits: int) -> tuple[int, int, int]:
        n = 1 << m

        def vote(x: int) -> int:
            return bits >> x & 1

        edge = tuple(
            tuple(int(vote(x) == vote(x ^ (1 << j))) for x in range(n))
            for j in range(m)
        )
        d = max(map(sum, edge))

        @cache
        def game(mask: int, a: int) -> tuple[int, int]:
            unseen = [j for j in range(m) if not mask >> j & 1]
            alive = [x for x in range(n) if x & mask == a]
            fixed = max(sum(edge[j][x] for x in alive) for j in unseen)
            value = n * fixed
            free = fixed
            if len(unseen) > 1:
                for j in unseen:
                    b = 1 << j
                    p, u = game(mask | b, a)
                    q, v = game(mask | b, a | b)
                    value = max(value, p + q - d * len(alive))
                    free = max(free, u + v)
            return value, free

        penalized, free = game(0, 0)
        assert free <= n and penalized == d * n
        return d, free, n

    for m in (2, 3, 4):
        n = 1 << m
        records = 0
        best = Q(1)
        for support in combinations(range(1, n), n // 2):
            d, free, _ = solve(m, sum(1 << i for i in support))
            records += 2
            if d:
                best = max(best, Q(free, d))
            else:
                assert free == 0
        print(
            "Ordinary bits", m, "balanced laws", records, "best uncharged ratio", best
        )


def main() -> None:
    # A single control and two payloads witness equality for one inspection.
    assert audit(((1, 2),), 4) == (Q(1, 4), Q(1, 2), Q(1), 8)
    for h in (1, 2):
        fixed, chosen, charge, n = audit(*design(h))
        m, d, cap, _ = levels(h)
        assert n == 1 << m and fixed == d and chosen == Q(1, 2) and charge <= cap
        print(
            "Enumerated",
            n,
            "ordinary files. Fixed",
            fixed,
            "adaptive",
            chosen,
            "mean selection cost",
            charge,
        )
    small_optima()
    for h in range(1, 65):
        m, d, cap, length = levels(h)
        if h == 20:
            assert m == 41_943_041 and 2 * d * 1_048_576 == 1
            print(
                "Grades kept",
                m,
                "positions eligible",
                length,
                "fixed",
                d,
                "adaptive 1/2",
                "ratio",
                Q(1, 2) / d,
            )
            print("Selection charge below", (8 << h) // 3 + 1)
    print("Rational certificates checked through 64 screening levels")


if __name__ == "__main__":
    main()
