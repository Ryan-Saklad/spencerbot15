"""Exhaustive fixed-pedigree search using only the Python 3.13 standard library.

A pedigree is a tuple of bit masks indexed by child. Each set bit is a
parent. Labels are positions reused across generations. A loop means a
parent teaches the next occupant of the same position.
"""

from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import permutations
from math import factorial, prod

type Graph = tuple[int, ...]
type Parts = tuple[int, ...]


def partitions(n: int, hi: int | None = None) -> Iterator[Parts]:
    if n == 0:
        yield ()
    for t in range(min(n, hi or n), 1, -1):
        for rest in partitions(n - t, t):
            yield (t,) + rest


def circles(parts: Parts) -> Graph:
    """One edge per child in the parent multigraph. A 2-cycle is a pair of parallel edges."""
    masks: list[int] = []
    base = 0
    for k in parts:
        assert k >= 2
        masks.extend((1 << (base + i)) | (1 << (base + (i + 1) % k)) for i in range(k))
        base += k
    return tuple(masks)


def automorphisms(g: Graph) -> list[Graph]:
    """Relabelings preserving the entire parent multigraph, including edge multiplicities."""
    n = len(g)
    pairs = [tuple(i for i in range(n) if m >> i & 1) for m in g]
    edges = sorted(g)
    return [
        p
        for p in permutations(range(n))
        if sorted((1 << p[i]) | (1 << p[j]) for i, j in pairs) == edges
    ]


def rename(g: Graph, p: Graph) -> Graph:
    """Apply the same permutation to parent and child labels."""
    out = [0] * len(g)
    for i, m in enumerate(g):
        u = (m & -m).bit_length() - 1
        v = m.bit_length() - 1
        out[p[i]] = (1 << p[u]) | (1 << p[v])
    return tuple(out)


def representatives(parts: Parts) -> Iterator[tuple[Graph, int]]:
    """One graph per isomorphism class, with its number of labeled realizations."""
    m = sum(parts)
    g = circles(parts)
    group = automorphisms(g)
    factors = Counter(parts)
    assert len(group) == prod(
        factorial(a) * (2 if k == 2 else 2 * k) ** a for k, a in factors.items()
    )
    graphs = set(permutations(g))
    assert len(graphs) == factorial(m) // 2 ** parts.count(2)
    for a in sorted(graphs):
        if a in graphs:
            orbit = {rename(a, p) for p in group}
            assert orbit <= graphs
            graphs -= orbit
            yield a, len(orbit) * (factorial(m) // len(group))
    assert not graphs


def period(g: Graph) -> int:
    """Period by cycle lengths, or zero for a disconnected regular digraph."""
    from math import gcd

    # Traverse the reversed graph, which has the same period. A balanced
    # weakly connected graph is strongly connected.
    distance = {0: 0}
    queue = [0]
    step = 0
    for i in queue:
        for j in range(len(g)):
            if g[i] & (1 << j):
                if j not in distance:
                    distance[j] = distance[i] + 1
                    queue.append(j)
                step = gcd(step, distance[i] + 1 - distance[j])
    return step if len(queue) == len(g) else 0


def mixing(g: Graph) -> int | None:
    """Least common length of walks between all ordered pairs, if it exists."""
    full = (1 << len(g)) - 1
    parents = [((a & -a).bit_length() - 1, a.bit_length() - 1) for a in g]
    row = tuple(1 << j for j in range(len(g)))
    seen: set[Graph] = set()
    while min(row) != full:
        if row in seen:
            return None
        seen.add(row)
        row = tuple(row[i] | row[j] for i, j in parents)
    return len(seen)


def reverse(g: Graph) -> Graph:
    return tuple(
        sum(1 << j for j, v in enumerate(g) if v >> i & 1) for i in range(len(g))
    )


def three(g: Graph, r: F) -> F:
    """Exact marginal probability of loss by the third generation."""
    p = 1 - r * r
    return sum(
        (
            p ** s.bit_count()
            * (1 - p) ** (len(g) - s.bit_count())
            * prod(1 - p + p * r ** ((s & t).bit_count()) for t in g)
            for s in range(1 << len(g))
        ),
        F(),
    )


def trace_formula(parts: Parts, r: F) -> F:
    """Product of cycle traces computed by the characteristic recurrence."""
    p = 1 - r * r
    tr = r * r + p * (r * r + p * r * r)
    det = r * r * p * p * r * r * (1 - r) ** 2
    vals = [F(2), tr]
    while len(vals) <= max(parts):
        vals.append(tr * vals[-1] - det * vals[-2])
    return prod((vals[k] for k in parts), start=F(1))


def cuts(g: Graph) -> int:
    """Recursion on the sets of children with two surviving parents. Requires mixing."""
    m = len(g)
    full = (1 << m) - 1
    sends = [sum(1 << j for j, v in enumerate(g) if v >> i & 1) for i in range(m)]
    usable = [full] * (full + 1)
    for missing in range(1, full + 1):
        u = missing & -missing
        usable[full ^ missing] = (
            usable[full ^ (missing ^ u)] & ~sends[u.bit_length() - 1]
        )
    cache = [0] * (full + 1)
    cache[0] = 1

    def total(a: int) -> int:
        if cache[a]:
            return cache[a]
        b = a
        c = 1
        while b:
            c += total(usable[b])
            b = (b - 1) & a
        cache[a] = c
        return c

    return sum(total(usable[s]) for s in range(full))


@dataclass(frozen=True)
class Case:
    parts: Parts
    graph: Graph
    weight: int
    depth: int | None
    count: int | None


def census(m: int) -> Iterator[Case]:
    for parts in partitions(m):
        for g, w in representatives(parts):
            h = mixing(g)
            yield Case(parts, g, w, h, cuts(g) if h is not None else None)


def report(m: int) -> None:
    rows = list(census(m))
    valid = [r for r in rows if r.count is not None]
    print(
        "size",
        m,
        "all",
        len(rows),
        sum(r.weight for r in rows),
        "mixing",
        len(valid),
        sum(r.weight for r in valid),
    )
    for p in partitions(m):
        cls = [r for r in rows if r.parts == p]
        choose = [r for r in cls if r.count is not None]
        counts = sorted({r.count for r in choose if r.count is not None})
        if not counts:
            continue
        lo, hi = counts[0], counts[-1]
        win = [r for r in choose if r.count == lo]
        print(
            p,
            len(cls),
            len(choose),
            lo,
            hi,
            len(win),
            sum(r.weight for r in win),
            win[0].depth,
            win[0].graph,
            counts[:3],
        )
    print("highest", max(valid, key=lambda r: r.count or 0))


if __name__ == "__main__":
    for size in range(2, 9):
        report(size)
