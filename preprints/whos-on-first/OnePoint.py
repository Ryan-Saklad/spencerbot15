"""Reproduce the seven-report example and certify its full cost curve.

The only input is OnePoint.txt. A row lists the five integer scores in
hexadecimal. The optimum for each ceiling is checked by matching an
explicit score assignment with an integral flow of the same value.
"""

from collections import deque
from dataclasses import dataclass
from itertools import chain, pairwise, permutations
from pathlib import Path

type Table = list[list[int]]
type Arc = tuple[int, int, int]

K = 5
B = 7
ROWS = 1 << B
SIZE = ROWS * K
START, END = SIZE, SIZE + 1
BIG = B * (ROWS // 2) * K + 1


def orders(table: Table) -> Table:
    assert len(table) == ROWS
    assert all(len(row) == len(set(row)) == K and min(row) >= 0 for row in table)
    return [sorted(range(K), key=row.__getitem__) for row in table]


def covers(ranks: Table) -> list[Arc]:
    arcs: list[Arc] = []
    for s, row in enumerate(ranks):
        for i, j in pairwise(row):
            arcs.append((K * s + i, K * s + j, 1))
        for bit in range(B):
            t = s | (1 << bit)
            if t != s:
                arcs.extend((K * s + i, K * t + i, 0) for i in range(K))
    return arcs


def losses(table: Table) -> list[tuple[int, int, int, int, int]]:
    """All strict inclusions, including those skipping several reports."""
    return [
        (s, t, i, table[s][i], table[t][i])
        for s in range(ROWS)
        for t in range(ROWS)
        for i in range(K)
        if s != t and s | t == t and table[s][i] > table[t][i]
    ]


def longest(
    vertices: list[int], arcs: list[Arc], reduced: Arc | None = None
) -> tuple[list[int], list[int]]:
    """Maximum length and number of maximizing paths ending at each vertex."""
    outgoing: list[list[tuple[int, int]]] = [[] for _ in vertices]
    for u, v, length in arcs:
        outgoing[u].append((v, length - int((u, v, length) == reduced)))
    distance, ways = [0] * SIZE, [1] * SIZE
    for u in vertices:
        for v, length in outgoing[u]:
            z = distance[u] + length
            if z > distance[v]:
                distance[v], ways[v] = z, ways[u]
            elif z == distance[v]:
                ways[v] += ways[u]
    return distance, ways


def locations(ranks: Table, arcs: list[Arc]) -> None:
    vertices = [K * s + i for s, row in enumerate(ranks) for i in row]
    reverse = [(v, u, length) for u, v, length in arcs]
    left, count = longest(vertices, arcs)
    right, back = longest(vertices[::-1], reverse)
    assert max(left) == max(right) == 13
    paths = sum(n for n, d in zip(count, left, strict=True) if d == 13)
    common = [
        (u, v, w)
        for u, v, w in arcs
        if w == 0 and left[u] + right[v] == 13 and count[u] * back[v] == paths
    ]
    assert paths == 70
    assert [(u // K, v // K, u % K) for u, v, _ in common] == [
        (0, 4, 4),
        (4, 6, 3),
        (6, 70, 4),
    ]
    print(f"{paths} longest paths. Three possible one-point retractions.")
    # Restoring monotonicity requires raising every entry below left.
    # For each placement, low and high witness opposite extremes.
    for (u, v, w), least, rows in zip(common, (48, 46, 44), (15, 14, 13), strict=True):
        low, _ = longest(vertices, arcs, (u, v, w))
        rev, _ = longest(vertices[::-1], reverse, (v, u, w))
        high = [12 - d for d in rev]
        assert all(x <= y for x, y in zip(low, high, strict=True))
        forced = sum(x == y for x, y in zip(low, high, strict=True))
        assert forced == 494
        assert low[u] == high[u] == left[u] == left[v]
        assert low[v] == high[v] == low[u] - 1
        for scores, expected in ((low, least + 12), (high, least)):
            table = [scores[i : i + K] for i in range(0, SIZE, K)]
            assert orders(table) == ranks
            assert losses(table) == [(u // K, v // K, u % K, low[u], low[v])]
            restored = [max(a, b) for a, b in zip(scores, left, strict=True)]
            changed = {i for i in vertices if scores[i] < left[i]}
            assert len(changed) == expected
            assert sum(restored) - sum(scores) == expected
            assert len({i // K for i in changed}) == rows
            repair = [restored[i : i + K] for i in range(0, SIZE, K)]
            assert orders(repair) == ranks and not losses(repair)
            assert max(restored) == 13
        print(
            f"Masks {u // K} to {v // K}, author {u % K + 1}, "
            f"{low[u]} to {low[v]}. Forced entries {forced}/{SIZE}. "
            f"Repair costs {least} to {least + 12} across {rows} profiles."
        )


@dataclass
class Edge:
    target: int
    reward: int
    residual: int
    twin: int


def curve(ranks: Table, arcs: list[Arc]) -> None:
    graph: list[list[Edge]] = [[] for _ in range(SIZE + 2)]
    forward: list[tuple[int, Edge, int]] = []

    def add(u: int, v: int, reward: int, capacity: int) -> None:
        e = Edge(v, reward, capacity, len(graph[v]))
        graph[u].append(e)
        graph[v].append(Edge(u, -reward, 0, len(graph[u]) - 1))
        forward.append((u, e, capacity))

    for i in range(SIZE):
        add(START, i, 0, BIG)
        add(i, END, 0, BIG)
    for u, v, length in arcs:
        add(u, v, length, BIG if length else 1)

    def improve(cap: int) -> list[int] | None:
        d, pred = [-1] * len(graph), [(-1, -1)] * len(graph)
        d[START], d[END] = 0, cap
        todo = deque([START, END])
        queued = [False] * len(graph)
        while todo:
            a = todo.popleft()
            queued[a] = False
            for j, edge in enumerate(graph[a]):
                b = edge.target
                if edge.residual and d[b] < d[a] + edge.reward:
                    d[b], pred[b] = d[a] + edge.reward, (a, j)
                    assert d[b] < BIG
                    if not queued[b]:
                        todo.append(b)
                        queued[b] = True
        if d[END] == cap:
            return d[:SIZE]
        node = END
        while node != START:
            a, j = pred[node]
            assert a >= 0
            e = graph[a][j]
            e.residual -= 1
            graph[node][e.twin].residual += 1
            node = a
        return None

    print("Ceiling, minimum total retraction across covers, paths in lower bound")
    for cap in range(13, 3, -1):
        while (scores := improve(cap)) is None:
            pass
        table = [scores[i : i + K] for i in range(0, SIZE, K)]
        assert orders(table) == ranks and max(scores) <= cap
        cost = sum(max(0, scores[u] - scores[v]) for u, v, w in arcs if not w)
        balance, reward = [0] * len(graph), 0
        for u, e, capacity in forward:
            units = capacity - e.residual
            assert 0 <= units <= capacity
            balance[u] -= units
            balance[e.target] += units
            reward += units * e.reward
        assert not any(balance[:SIZE])
        assert -balance[START] == balance[END]
        assert reward - balance[END] * cap == cost
        print(cap, cost, balance[END], sep=", ")


def main() -> None:
    words = Path(__file__).with_name("OnePoint.txt").read_text().split()
    table = [[int(c, 16) for c in word] for word in words]
    ranks = orders(table)
    assert set(map(tuple, ranks)) == set(permutations(range(K)))
    assert max(map(max, table)) == 12
    assert sum(table[-1]) - sum(table[0]) == 40
    assert losses(table) == [(6, 70, 4, 6, 5)]
    assert table[6] == [2, 1, 3, 5, 6]
    arcs = covers(ranks)
    vertices = [K * s + i for s, row in enumerate(ranks) for i in row]
    floor, _ = longest(vertices, arcs)
    data = [max(a, b) for a, b in zip(chain.from_iterable(table), floor, strict=True)]
    restored = [data[i : i + K] for i in range(0, SIZE, K)]
    assert orders(restored) == ranks and not losses(restored)
    assert max(data) == 13 and sum(data) - sum(map(sum, table)) == 50
    assert (
        sum(a < b for a, b in zip(chain.from_iterable(table), floor, strict=True)) == 50
    )
    assert sum(a != b for a, b in zip(table, restored, strict=True)) == 13
    # Reprice a single entry. Every other payment is unchanged.
    table[6][4] = 4
    assert not losses(table)
    missing = set(permutations(range(K))) - set(map(tuple, orders(table)))
    assert missing == {(1, 0, 2, 3, 4)}
    print("Seven reports. All 120 orders with one retraction, 119 after correction.")
    assert (
        sum(a < b for a, b in zip(chain.from_iterable(table), floor, strict=True)) == 51
    )
    print(
        "Preserving all 120 posted orders requires changing 50 scores in 13 profiles."
    )
    locations(ranks, arcs)
    curve(ranks, arcs)


if __name__ == "__main__":
    main()
