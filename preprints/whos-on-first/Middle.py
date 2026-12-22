"""The 4-name support certificate. All checks use integer arithmetic."""

from fractions import Fraction
from itertools import combinations, permutations
from math import comb

type Order = tuple[int, ...]
type Row = tuple[int, ...]


def signs(order: Order) -> Row:
    return tuple(
        1 if order.index(a) < order.index(b) else -1
        for a, b in combinations(range(4), 2)
    )


def rank(rows: list[Row]) -> int:
    # Eliminate over the rationals by integer cross-multiplication.
    a = [list(v) for v in rows]
    r = 0
    for j in range(6):
        for i in range(r, len(a)):
            if a[i][j]:
                a[r], a[i] = a[i], a[r]
                break
        else:
            continue
        for i in range(r + 1, len(a)):
            a[i] = [a[r][j] * x - a[i][j] * y for x, y in zip(a[i], a[r], strict=True)]
        r += 1
    return r


def admissible(products: set[Row]) -> bool:
    # If the antipode of v is absent, the double flips are compulsory.
    for v in products:
        if tuple(-x for x in v) in products:
            continue
        for i in range(3):
            if tuple(x if j == i else -x for j, x in enumerate(v)) not in products:
                return False
    return True


def canonical(order: Order) -> Order:
    return min(order, order[::-1])


def test_middle() -> None:
    orders = [p for p in permutations(range(4)) if p == canonical(p)]
    assert len(orders) == 12
    comp = {o: signs(o) for o in orders}
    # Lexicographic pair order puts complementary edges at opposite ends.
    match = {o: tuple(v[i] * v[-1 - i] for i in range(3)) for o, v in comp.items()}
    survivors: set[frozenset[Order]] = set()
    for mask in range(1 << len(orders)):
        sub = [p for i, p in enumerate(orders) if mask >> i & 1]
        if any(
            len({sorted(t, key=p.index)[1] for p in sub}) < 3
            for t in combinations(range(4), 3)
        ):
            continue
        if rank([comp[p] for p in sub]) > 4 or not admissible({match[p] for p in sub}):
            continue
        survivors.add(frozenset(sub))
    cycles = {frozenset(canonical(p[i:] + p[:i]) for i in range(4)) for p in orders}
    assert survivors == cycles and len(cycles) == 3
    print(
        "4096 supports modulo reversal. Exactly three survive, one per undirected cycle."
    )
    n = 513
    m = comb(n, 2)
    t = comb(n, 3)
    assert (3 * t + 9) // 10 == 6710861
    assert m + 1 == 131329
    collision = (1 + (Fraction(m * m, 511) - m) / (2 * t)) / 4
    assert collision == Fraction(914693, 2088968)
    assert collision > Fraction(1, 3) + 2 * Fraction(228, 1000) ** 2
    print(
        "At least 6710861 deficient triples. At least 131329 orders with triple fairness."
    )
    print("Average middle-match probability at least", collision)


if __name__ == "__main__":
    test_middle()
