"""Check the registrar's mailing schedules. Python 3.13, standard library.

There are t questions left, t+k untouched agreeing labels and k hidden
arrows. Count placements of distinguishable directed arrows on distinct
labels. Each of the (t+k) falling (2k) placements has equal probability.
The reduction from mixed queries to this game is proved in the paper.
"""

from fractions import Fraction
from functools import cache
from math import comb, factorial, perm


def placements(t: int, k: int) -> int:
    return perm(t + k, 2 * k)


def ways(t: int, k: int, b: int, j: int) -> int:
    """Place j detected arrows with tails in batch b and heads outside."""
    return comb(k, j) * perm(b, j) * perm(t + k - b, j)


def openings(t: int, k: int, r: int) -> list[int]:
    """Winning counts for each opening size, adapting later sizes to replies."""
    assert r >= 2
    return [
        sum(
            ways(t, k, b, j) * adaptive(t - b, k - j, r - 1)
            for j in range(min(b, k) + 1)
        )
        for b in range(t + 1)
    ]


@cache
def adaptive(t: int, k: int, r: int) -> int:
    if t < k:
        return 0
    if k == 0:
        return 1
    if r == 1:
        # All tails must be among the questions, all heads among omissions.
        return perm(t, k) * factorial(k)
    return max(openings(t, k, r))


def balanced(t: int, r: int) -> int:
    """Evaluate the proposed schedule for two arrows without optimization.

    Work from the last mailing back to the first. After each step, one
    and two count the winning placements in the processed suffix for
    one and two remaining arrows respectively.
    """
    small, extra = divmod(t, r)
    one = two = suffix = 0
    for i in reversed(range(r)):
        b = small + int(i < extra)
        two += b * (suffix + 2) * (2 * one + (b - 1) * (suffix + 1))
        one += b * (suffix + 1)
        suffix += b
    assert suffix == t
    return two


def two_arrows() -> None:
    for t in range(2, 37):
        for r in range(1, t + 1):
            assert balanced(t, r) == adaptive(t, 2, r)
    print("Balanced schedules match the adaptive optimum for 2 <= t <= 36, all r.")

    t = 511
    p = {r: Fraction(balanced(t, r), placements(t, 2)) for r in range(1, t + 1)}
    assert all(p[r] < p[r + 1] for r in range(1, t))
    assert p[1] == Fraction(1, comb(513, 2))
    assert p[2] == Fraction(4243711, 67108608)
    assert p[t] == Fraction(1, 4)
    gain = p[t] - p[t - 1]
    assert gain == Fraction(1, 262656)
    print("511 checks, two arrows. Strictly increasing success probability.")
    print("Mailings  Probability")
    for r in (1, 2, 3, 4, 10, 100, 509, 510, 511):
        print(f"{r:8}  {p[r]}")
    print("Gain from last mailing:", gain)
    for digits, target in ((3, 510), (4, 511)):
        # Fraction.__round__ rounds to nearest, ties to even, with no floats.
        first = min(r for r, v in p.items() if round(100 * v, digits) == 25)
        assert first == target
        print(f"First reported as 25% at {digits} decimal places: {first} mailings.")
    count = sum(v.denominator.bit_count() > 1 for v in p.values())
    assert count == 510
    print("Non-dyadic probabilities:", count)


def maximizers(values: list[int]) -> list[int]:
    top = max(values)
    return [i for i, v in enumerate(values) if v == top]


def three_mailings(
    t: int,
    k: int,
    first: int,
    second: list[list[int]],
    fixed: tuple[int, int, int],
    difference: Fraction,
) -> None:
    """Compare preassigned sizes and adaptive sizes, allowing empty batches."""
    scores = openings(t, k, 3)
    assert maximizers(scores) == [first]
    x = t - first
    print(f"{t} checks, {k} arrows, three mailings. Unique best opening: {first}.")
    for j in range(k + 1):
        choices = maximizers(openings(x, k - j, 2))
        if j == k:
            assert choices == list(range(x + 1))
            print(f"After {j} hits, any second size from 0 through {x}.")
        else:
            assert choices == second[j]
            print(f"After {j} hits, optimal second sizes: {choices}.")

    best = -1
    plans: list[tuple[int, int, int]] = []
    # The adaptive value for an opening bounds every fixed plan with
    # that opening. Skip only those strictly below the incumbent.
    for b in sorted(range(t + 1), key=lambda i: -scores[i]):
        if scores[b] < best:
            break
        suffixes = [openings(t - b, k - j, 2) for j in range(min(b, k) + 1)]
        for c in range(t - b + 1):
            v = sum(ways(t, k, b, j) * row[c] for j, row in enumerate(suffixes))
            assert v <= scores[b]
            if v > best:
                best, plans = v, []
            if v == best:
                plans.append((b, c, t - b - c))
    assert plans == [fixed]
    denom = placements(t, k)
    flexible = Fraction(max(scores), denom)
    committed = Fraction(best, denom)
    assert flexible - committed == difference > 0
    print("Unique best fixed sizes:", fixed)
    print("Adaptive:", flexible)
    print("Fixed:", committed)
    print("Difference:", difference)


def largest_gain() -> None:
    # Use N=2t+h, 0<h<t. Compare reduced rational numbers directly.
    gains = {
        (t, 1024 - 2 * t): Fraction(comb(1024 - t, t), 2 ** (1024 - 2 * t))
        for t in range(1024 // 3 + 1, 512)
    }
    maximum = max(gains.values())
    assert [pair for pair, value in gains.items() if value == maximum] == [(388, 248)]
    assert 36591 * 10**104 < maximum < 36592 * 10**104
    print("1,024 authors. Unique largest gain at t = 388 and h = 248.")
    print("3.6591 x 10^108 < gain < 3.6592 x 10^108.")


if __name__ == "__main__":
    two_arrows()
    three_mailings(9, 3, 3, [[4], [3], [3]], (3, 3, 3), Fraction(1, 6930))
    three_mailings(
        510,
        4,
        171,
        [[171], [170], [170], [169, 170]],
        (171, 170, 169),
        Fraction(7726643, 376054891515840),
    )
    largest_gain()
