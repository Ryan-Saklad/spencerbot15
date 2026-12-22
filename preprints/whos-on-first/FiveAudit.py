"""Audit both seven-report order tables and the costs of each fixed assignment."""

from itertools import pairwise, permutations
from pathlib import Path

type Row = tuple[int, ...]


def check(filename: str, ceiling: int, bill: int, omitted: Row | None) -> None:
    words = Path(__file__).with_name(filename).read_text().split()
    rows = [tuple(int(c, 16) for c in word) for word in words]
    names = range(5)
    assert len(rows) == 128
    assert all(len(row) == len(set(row)) == 5 for row in rows)
    orders = [tuple(sorted(names, key=row.__getitem__)) for row in rows]
    wanted = set(permutations(names))
    if omitted is not None:
        wanted.remove(omitted)
    assert set(orders) == wanted
    distances: list[Row] = []
    for source in names:
        dist: list[list[int]] = []
        for mask, order in enumerate(orders):
            d = [-1000] * 5
            if mask == 0:
                d[source] = 0
            for bit in range(7):
                if mask >> bit & 1:
                    prev = mask ^ (1 << bit)
                    for i in names:
                        assert rows[prev][i] <= rows[mask][i]
                        d[i] = max(d[i], dist[prev][i])
            for i, j in pairwise(order):
                d[j] = max(d[j], d[i] + 1)
            dist.append(d)
        distances.append(tuple(dist[-1]))
    total = max(sum(distances[i][p[i]] for i in names) for p in permutations(names))
    assert max(map(max, distances)) == max(map(max, rows)) == ceiling
    assert total == sum(rows[-1]) - sum(rows[0]) == bill
    print(f"{filename}: 7 reports, 128 profiles, 448 edges, {len(wanted)} orders.")
    print(f"For this fixed assignment, the optimal costs are M = {ceiling} and L = {bill}.")


if __name__ == "__main__":
    check("FiveScores.txt", 13, 43, None)
    # Scores increase along this tuple, so its first name is ranked last.
    check("PartialFiveScores.txt", 12, 40, (3, 1, 0, 4, 2))
