"""Two desks. Directed partitions, file counts and exact moments of a retry audit.

Counts are unnormalized where stated. The small-graph test uses arbitrary
diagonal-one digraphs, including those that need not come from a docket.
"""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod

type Kernel = tuple[tuple[int, ...], ...]
type Docket = tuple[tuple[int, int], ...]


def direction(K: Kernel, w: tuple[int, ...], width: int) -> tuple[int, int]:
    live = set(range(len(w)))
    label = [-1] * len(w)

    def group(i: int, flip: bool) -> set[int]:
        return {j for j in live if (K[j][i] if flip else K[i][j])}

    blocks: list[int] = []
    while live:
        b = min(
            (group(i, f) for i in sorted(live) for f in (False, True)),
            key=lambda s: sum(w[i] for i in s),
        )
        assert b
        for i in b:
            label[i] = len(blocks)
        blocks.append(sum(w[i] for i in b))
        live -= b
    assert len(blocks) <= width
    F = edit = 0
    for i, j in product(range(len(K)), repeat=2):
        F += w[i] * w[j] * K[i][j]
        edit += w[i] * w[j] * (K[i][j] != (label[i] == label[j]))
    slack = 3 * (F - sum(b * b for b in blocks))
    assert edit <= slack
    assert 3 * sum(w) ** 2 + width * edit <= 3 * width * F
    if sum(w) ** 2 == width * F:
        assert len(blocks) == width and len(set(blocks)) == 1 and edit == 0
    return edit, slack


def directions() -> None:
    vertices = range(4)
    pairs = [(i, j) for i in vertices for j in vertices if i != j]
    counts: Counter[int] = Counter()
    tight = 0
    for z in range(1 << len(pairs)):
        a = {(i, j): z >> b & 1 for b, (i, j) in enumerate(pairs)}
        K = tuple(tuple(a.get((i, j), 1) for j in vertices) for i in vertices)
        width = next(
            k
            for k in (4, 3, 2, 1)
            if any(
                all(not K[i][j] for i, j in combinations(p, 2))
                for p in permutations(vertices, k)
            )
        )
        counts[width] += 1
        for w in [(1, 1, 1, 1), (1, 2, 3, 5), (2, 5, 1, 2)]:
            edits, slack = direction(K, w, width)
            tight += int(0 < edits == slack)
    print("All directed four-file matrices sorted by width", sorted(counts.items()))
    print("Positive edit equality for the displayed greedy procedure", tight)


def subsets(n: int, a: int) -> list[int]:
    return [sum(1 << j for j in s) for s in combinations(range(n), a)]


def desk() -> None:
    # Uniform three-cycle. Under either nonconstant binary classification
    # the six failures cost five same-class pairs and three errors.
    cycle = tuple(tuple(int(i != (j + 1) % 3) for j in range(3)) for i in range(3))
    assert sum(map(sum, cycle)) == 6
    for colors in product(range(2), repeat=3):
        same = sum(z * z for z in Counter(colors).values())
        errors = sum(
            abs(cycle[i][j] - int(colors[i] == colors[j]))
            for i, j in product(range(3), repeat=2)
        )
        assert errors == 3
        assert (same == 5) == (len(set(colors)) == 2)
    print("Three-cycle forces the optimal edit coefficient", Q(6 - 5, 3))
    for a, b, t in product(range(1, 6), range(1, 6), range(5)):
        if t >= min(a, b):
            continue
        m = a + b - 2 * t
        pool = (1 << m) - 1
        common = ((1 << t) - 1) << m
        choices = subsets(m, a - t)
        W = comb(m, a - t)
        assert len(choices) == W
        gains = Counter(
            ((x | common) & ((pool ^ y) | common)).bit_count()
            for x, y in product(choices, repeat=2)
        )
        assert gains[t] == W and min(gains) == t and sum(gains.values()) == W * W
        if a == b == 2 and t == 0:
            assert gains == {0: 6, 1: 24, 2: 6}
            print("Four proposals, number of advances", sorted(gains.items()))
    assert comb(24, 12) == 2704156
    print("One referral, 24 proposals", Q(comb(24, 12) - 1, comb(24, 12)))
    with localcontext() as ctx:
        ctx.prec = 28
        print(
            "Failure with 512 approvals on each desk",
            f"{Decimal(1) / comb(1024, 512):.9E}",
        )


def audit(deck: Docket, M: int, N: int, r: int) -> int:
    m = len(deck)
    cards = range(m)
    K = tuple(tuple(int(not x & y) for _, y in deck) for x, _ in deck)
    assert all(K[i][i] for i in cards)
    q = [Q(sum(K[i]), m) for i in cards]
    F = sum((z**r for z in q), Q(0)) / m

    def joint(i: int, j: int) -> Q:
        same = Q(sum(K[i][h] * K[j][h] for h in cards), m)
        return ((N - 1) * q[i] * q[j] + same) / N

    pred = sum((joint(i, i) ** r for i in cards), Q(0)) / (m * M)
    pred += (
        (M - 1)
        * sum((joint(i, j) ** r for i, j in product(cards, repeat=2)), Q(0))
        / (M * m * m)
    )
    # Enumerate every sample in the actual split estimator, including repeats.
    total = second = 0
    for tape in product(cards, repeat=M + r * N):
        value = sum(
            prod(sum(K[i][j] for j in tape[g : g + N]) for g in range(M, M + r * N, N))
            for i in tape[:M]
        )
        total += value
        second += value**2
    length: int = m ** (M + r * N)
    scale = M * N**r
    assert Q(total, length * scale) == F
    assert Q(second, length * scale**2) == pred
    assert pred >= F**2
    return length


def retry() -> None:
    project = [(1, 2), (2, 1), (4, 1), (4, 2)]
    draws = tasks = 0
    for idx in combinations_with_replacement(range(4), 3):
        deck = tuple(project[i] for i in idx)
        for M, N, r in product((1, 2), (1, 2), (1, 2, 3)):
            draws += audit(deck, M, N, r)
            tasks += 1
    print("Estimator comparisons", tasks, "ordered sample tuples", draws)


def rare() -> None:
    checks = 0
    for a in range(1, 5):
        W = comb(2 * a, a)
        pool = (1 << (2 * a)) - 1
        for s in range(1, a + 1):
            g = (1 << (a + s)) - 1
            G = (1 << (2 * a + s)) - 1
            H = comb(a + s, a)
            base = [(pool ^ y, y) for y in subsets(2 * a, a)]
            extra = (G ^ g, (1 << a) - 1)
            assert not extra[0] & extra[1] and extra not in base
            assert sum(not extra[0] & y for _, y in base) == H
            assert sum(not x & extra[1] for x, _ in base) == 1
            for lam in {Q(1) if H == W else Q(1, 2), Q(H, W)}:
                b = lam / H
                w = [b if not extra[0] & y else (1 - lam) / (W - H) for _, y in base]
                assert sum(w) == 1
                for r, u in product(range(1, 6), (Q(1, 73), Q(1, 4))):
                    archive = sum(z ** (r + 1) for z in w)
                    expected = (
                        (1 - u) ** (r + 1) * (archive - b ** (r + 1))
                        + (1 - u) * b * ((1 - u) * b + u) ** r
                        + u * ((1 - u) * lam + u) ** r
                    )
                    files = [*base, extra]
                    v = [*((1 - u) * z for z in w), u]
                    actual = sum(
                        (
                            v[i]
                            * sum(
                                (v[j] for j, (_, y) in enumerate(files) if not x & y),
                                Q(0),
                            )
                            ** r
                            for i, (x, _) in enumerate(files)
                        ),
                        Q(0),
                    )
                    assert actual == expected
                    checks += 1
    print("Checks of the perturbed-file decomposition", checks)


def main() -> None:
    directions()
    desk()
    retry()
    rare()


if __name__ == "__main__":
    main()
