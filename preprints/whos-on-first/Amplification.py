"""One erroneous point can force changes in half of all scores.

The supplied five-author table uses one base-36 digit per author, in
increasing mask order. The second construction is independent of it.
"""

from collections import Counter
from itertools import pairwise, permutations
from math import factorial
from pathlib import Path

type Row = tuple[int, ...]
type Table = list[Row]


def ranking(scores: Row) -> Row:
    return tuple(sorted(range(len(scores)), key=scores.__getitem__))


def minimum(predecessors: Table, order: Row) -> Row:
    row = [max((p[i] for p in predecessors), default=0) for i in range(len(order))]
    for a, b in pairwise(order):
        row[b] = max(row[b], row[a] + 1)
    return tuple(row)


def audit(table: Table, q: int, explicit: bool = False) -> int:
    n = len(table)
    k = len(table[0])
    h = k - 1
    mask = n // 2 if explicit else (1 << q) - 1
    assert all(len(row) == len(set(row)) == k and min(row) >= 0 for row in table)
    assert len(set(map(ranking, table))) == factorial(k)
    least: Table = []
    drops = []
    for s, row in enumerate(table):
        parents = [s ^ 1 << j for j in range(s.bit_length()) if s >> j & 1]
        for t in parents:
            for i in range(k):
                if table[t][i] > row[i]:
                    drops.append((t, s, i, table[t][i], row[i]))
        least.append(minimum([least[t] for t in parents], ranking(row)))
        assert least[-1] == tuple(x + int(bool(s & mask)) for x in row)
    assert drops == [
        (0, 1 << j, h, h, h - 1) for j in range(mask.bit_length()) if mask >> j & 1
    ]
    assert sum(a != b for s, t in zip(least, table) for a, b in zip(s, t)) == k * (
        n - (n >> q)
    )
    return max(map(max, table))


def starts(k: int, b: int, q: int) -> list[int]:
    n = [0] * k
    h = k - 1
    for i in range(1, b + 1):
        n = [
            n[c]
            + int(i <= q and c == h)
            + sum((n[a] + h - (c - a) % k) // h for a in range(k) if a != c)
            for c in range(k)
        ]
        assert sum(n) == (1 << i) - (1 << max(0, i - q))
    return n


def estimates() -> None:
    for k in range(2, 18):
        h = k - 1
        b = (factorial(k) - 1).bit_length()
        while (1 << b) - factorial(k) < k * k * h + k:
            if b > 1:
                for q in range(1, b + 1):
                    n = starts(k, b, q)
                    m = [max(0, factorial(h) - x) for x in n]
                    size = 1 << (b - q)
                    assert sum(m) <= size - 1 and m[h] <= size - 1 - (b - q)
                    if sum(m):
                        print(
                            f"k={k} b={b} q={q} missing {sum(m)}, starting with h {m[h]}"
                        )
            b += 1


def build(k: int, b: int, q: int) -> Table:
    h = k - 1
    mask = (1 << q) - 1
    identity = tuple(range(k))
    bins: dict[tuple[int, int], Table] = {}
    for p in permutations(range(k)):
        bins.setdefault((p[0], p[-1]), []).append(p)
    counts: Counter[int] = Counter()
    orders: dict[int, Row] = {}
    for s in range(1 << b):
        if not s & mask:
            continue
        parent = s ^ (1 << (s.bit_length() - 1))
        a = orders[parent][-1] if parent else h
        z = (a + 1 + counts[a] % h) % k
        counts[a] += 1
        orders[s] = bins[a, z][(counts[a] - 1) // h % factorial(k - 2)]
    assert [counts[i] for i in range(k)] == starts(k, b, q)
    remaining = set(permutations(range(k))) - set(orders.values()) - {identity}
    queue = iter(
        sorted(
            list(remaining) + [identity] * ((1 << (b - q)) - 1 - len(remaining)),
            key=lambda p: (p[0] == h, p),
        )
    )
    orders[0] = identity
    for s in sorted(range(1, 1 << b), key=int.bit_count):
        if s not in orders:
            orders[s] = next(queue, identity)
            assert s.bit_count() > 1 or orders[s][0] != h
    assert next(queue, None) is None
    rows: Table = []
    for s in range(1 << b):
        p = orders[s]
        if s & mask:
            rows.append(tuple(h * s.bit_count() - 1 + p.index(i) for i in range(k)))
        else:
            rows.append(minimum([rows[s ^ 1 << j] for j in range(b) if s >> j & 1], p))
    return rows


def main() -> None:
    estimates()
    words = Path(__file__).with_name("Amplification.txt").read_text().split()
    table = [tuple(int(c, 36) for c in word) for word in words]
    assert len(table) == 128 and len(table[0]) == 5
    assert audit(table, 1, True) == 24
    assert (
        sum(
            table[s][i] > table[t][i]
            for s in range(128)
            for t in range(128)
            if s != t and s | t == t
            for i in range(5)
        )
        == 1
    )
    print(
        "One point lost, exactly 320 scores corrected. Ceiling 24 before repair, 25 after."
    )
    for k in range(2, 8):
        b = (factorial(k) - 1).bit_length()
        for q in range(1, b + 1):
            assert audit(build(k, b, q), q) == (k - 1) * (b + 1) - 1
            if k == 5:
                print(
                    f"Five authors, {q} point{'s' if q != 1 else ''} lost, {5 * (128 - (128 >> q))} scores corrected."
                )
    print(
        "Every loss budget from one through the minimum report count checked at two through seven authors."
    )


if __name__ == "__main__":
    main()
