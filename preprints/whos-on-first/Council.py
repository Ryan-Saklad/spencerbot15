"""Exact certificate for the 13-seat construction in Who's on First?

Bits 0,...,8 are ordinary seats. Bits 9,...,12 are the four chairs.
An author is indexed by one conflict-free committee. Scores use kL as
denominator. No enumeration of 2^1024 coalitions is needed.
"""

from itertools import permutations
from math import comb, lcm, prod
from random import Random

K = 1024
M = K // 2
L = lcm(*range(1, K))
CHAIRS = (0b1, 0b110, 0b111000, 0b111000000)
N = 13


def admissible(word: int) -> bool:
    chairs = word >> 9
    if not chairs:
        return True
    return chairs.bit_count() == 1 and not (word & CHAIRS[chairs.bit_length() - 1])


def scale(r: int) -> int:
    w = (K - 1) * comb(K - 2, r - 1)
    assert L % w == 0
    return L // w


def offsets() -> None:
    exceptions = []
    for b in range(10, 32):
        t = b.bit_length() - 1
        n = b + t
        m = 1 << (b - 1)
        degree = (1 << (t - 1)) if b <= 3 * (1 << (t - 1)) else (1 << t) - 1
        delta = 1 << (b - 2 - degree)
        success = []
        for s in range(1, n + 2):
            if prod(range(s, 2 * s)) % (m - s):
                success.append(s)
            else:
                exceptions.append((b, s))
        assert len(success) >= n and m // 4 > 2 * n + 1
        assert success[b - 2] <= delta - 3
        assert all((s & -s) <= delta for s in success[:n])
    assert exceptions == [(10, 8), (11, 12), (13, 16), (15, 16), (16, 8), (17, 16)]
    print("Offsets, capacities and powers of two checked from 10 to 31.")


def main() -> None:
    offsets()
    names = [i for i in range(1 << N) if admissible(i)]
    authors = set(names)
    assert len(names) == K
    assert [sum(i >> 9 == 1 << c for i in names) for c in range(4)] == [
        256,
        128,
        64,
        64,
    ]
    sizes = [M - v - 1 for v in range(N)]
    weights = [scale(r) for r in sizes]
    sums = [0]
    for weight in weights:
        sums.extend([i + weight for i in sums])
    assert len(set(sums)) == 1 << N
    assert 4 * N * (N - 1) * (32**19 + 45**19) < 64**19
    pairs: list[set[int]] = []
    gains: list[dict[int, int]] = []
    mean = L
    rng = Random(713)
    for v, (r, d) in enumerate(zip(sizes, weights, strict=True)):
        bit = 1 << v
        plus = {i for i in names if i & bit}
        minus = {i ^ bit for i in plus}
        q = len(minus)
        assert q == len(plus) and q % 32 == 0 and d % 64 == 0 and M - q >= 32
        padding = set(rng.sample(sorted(authors - minus - plus), r - q))
        small = plus | padding
        large = authors - (minus | padding)
        pairs.extend((small, large))
        assert len(small) == r and len(large) == K - r and scale(K - r) == d
        mean += d * q
        g = {i: d * ((i in small) + (i in large) - 1) for i in names}
        assert all(g[i] == d * ((i in plus) - (i in minus)) for i in names)
        gains.append(g)
    assert (mean - L) % K == 0
    assert all(not a <= b for a, b in permutations(pairs, 2))
    scores = {i: mean - K * sums[i] for i in names}
    assert sum(scores.values()) == K * L
    assert min(scores.values()) > 0 and max(
        abs(s - L) for s in scores.values()
    ) <= K * K * scale(K // 4)
    assert len(set(scores.values())) == K
    # Compare signed score changes with the permutation given by toggling.
    for choice in names:
        chosen = [v for v in range(N) if choice & (1 << v)]
        result = set()
        for i in names:
            image = i
            total = scores[i]
            for v in chosen:
                candidate = image ^ (1 << v)
                if candidate in authors:
                    image = candidate
                total += K * gains[v][i]
            assert total == scores[image]
            if image == 0:
                assert i == choice
            result.add(image)
        assert result == authors
    print("Independent sets: 512 + 256 + 128 + 64 + 64 = 1024")
    print("All 8192 subset sums distinct. All 26 prescribed groups incomparable.")
    print("1024 permitted tables, 1024 different leaders, 1048576 exact score checks.")


if __name__ == "__main__":
    main()
