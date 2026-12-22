"""Exact checks for Who came 713th?. Number bits from the left."""

from itertools import permutations
from math import comb, lcm

B = 10
K: int = 1 << B
M = K // 2
L = lcm(*range(1, K))
ALL = set(range(K))


def weight(r: int) -> int:
    return (K - 1) * comb(K - 2, r - 1)


def bit(x: int, j: int) -> int:
    return (x >> (B - 1 - j % B)) & 1


def block(j: int) -> list[set[int]]:
    def cell(letter: int, sign: int) -> set[int]:
        return {
            x
            for x in ALL
            if (bit(x, j + 1) ^ bit(x, j + 3)) == letter and bit(x, j) == sign
        }

    p = [cell(z, 1) for z in (0, 1)]
    n = [cell(z, 0) for z in (0, 1)]
    assert all(len(a) == K // 4 for a in p + n)
    if j == 0:
        return p
    extra = [set(sorted(p[z])[: j + 1]) | set(sorted(n[z])[: j + 1]) for z in (0, 1)]
    return [p[z] | extra[1 - z] for z in (0, 1)] + [
        ALL - (n[z] | extra[1 - z]) for z in (0, 1)
    ]


def initial(scores: list[int]) -> None:
    """Check deviations multiplied by 2L."""
    assert sum(scores) == 0 and len({v % 2 for v in scores}) == 1
    assert (
        max(map(abs, scores)) * weight(K // 4) <= 2 * K * L and min(scores) * K > -2 * L
    )


def main() -> None:
    assert 16 * B**2 * K * 6 ** (K // 8) < 7 ** (K // 8)
    assert comb(K - 2, K // 4 - 1) > (6 * K**4 + 8 * K) * 2 ** (3 * K // 4)
    assert (4 * B - 2) * 10**306 < 2**K
    sets = [block(j) for j in range(B)]
    flat = [s for group in sets for s in group]
    assert all(not a <= b for a, b in permutations(flat, 2))
    scales = [L // weight(K // 4 + 2 * j) for j in range(1, B + 1)]
    scales[0] = L // (2 * weight(K // 4))
    assert all(scales[i] > sum(scales[i + 1 :]) for i in range(B))
    changes: list[list[int]] = []
    for j, group in enumerate(sets):
        r = K // 4 + 2 * (j + 1)
        expected = [r, r, K - r, K - r] if j else [K // 4] * 2
        assert [len(s) for s in group] == expected
        assert L % (2 * weight(r)) == 0
        row = []
        coeff = [L // weight(len(s)) for s in group]
        for x in range(K):
            delta = sum(
                2 * c * (K * (x in s) - len(s))
                for c, s in zip(coeff, group, strict=True)
            )
            assert delta == 2 * K * scales[j] * (2 * bit(x, j) - 1)
            row.append(delta // K)
        changes.append(row)
    z = [-sum(col) // 2 for col in zip(*changes, strict=True)]
    initial(z)
    assert all(z[i] > z[i + 1] for i in range(K - 1))
    d = L // weight(M)
    a = d // 2
    first = [a * (B - 2 * x.bit_count()) + (B + 1) * (2 * x - K + 1) for x in range(K)]
    initial(first)
    prior = 0
    scores = z[:]
    positions = first[:]
    for step in range(K):
        y = step ^ (step >> 1)
        if step:
            j = B - (prior ^ y).bit_length()
            direction = 2 * bit(y, j) - 1
            scores = [
                s + direction * t for s, t in zip(scores, changes[j], strict=True)
            ]
            positions = [
                s + direction * d * (2 * bit(x, j) - 1) for x, s in enumerate(positions)
            ]
        prior = y
        assert all(s == z[x ^ y] for x, s in enumerate(scores))
        assert len(set(positions)) == K and positions[y] == max(positions)
    assert (15 - 1) ^ (713 - 1) == 710
    print("38 incomparable groups, 1 pair and 9 quartets.")
    print(
        "Both 1,024-setting menus verified. 1,048,576 author-position pairs in the public menu."
    )
    for y in (0, 1, 682, 710, 1023):
        print(format(y, "010b"), *((i ^ y) + 1 for i in (0, 1, 712, 1023)))


if __name__ == "__main__":
    main()
