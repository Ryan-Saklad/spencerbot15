"""Finite checks for the journal's author rankings. Python 3.13, standard library.

A table is indexed by a bit mask. Its row gives one score per author.
Higher scores come first. These tests concern the finite decoder only.
They make no assumption about which proof searches terminate.
"""

from fractions import Fraction
from itertools import permutations
from math import comb, factorial

type Row = tuple[int, ...]
type Table = tuple[Row, ...]

# Each token is a row of single-digit scores. The first mask is all zeros.
THREE = "012 213 032 453 012 423 432 453"
FOUR = """
0123 0143 0123 4153 0123 0543 3124 5764
0123 2143 4123 4563 0324 7564 4325 7865
0123 0453 0423 5463 2134 7654 4635 7865
3425 7465 7625 7865 6435 7865 7835 7865
"""


def decode(rows: str) -> Table:
    return tuple(tuple(map(int, word)) for word in rows.split())


def middle_layer(k: int) -> Table:
    """Place all orders except the two endpoint orders on a single layer."""
    assert k >= 3
    bits = 2
    while comb(bits, bits // 2) < factorial(k) - 2:
        bits += 1
    low = tuple(range(k))
    high = (*range(2 * k - 2, 3 * k - 3), 2 * k - 3)
    # Build scores from bottom to top. At each step give the next author
    # the smallest score above its predecessor and at least its initial score.
    final_order = (k - 1, *range(k - 1))
    orders = iter(p for p in permutations(low) if p not in (low, final_order))
    table: list[Row] = []
    for mask in range(1 << bits):
        level = mask.bit_count()
        if level < bits // 2:
            table.append(low)
        elif level > bits // 2:
            table.append(high)
        else:
            order = next(orders, low)
            row = list(low)
            previous = -1
            for author in order:
                previous = max(previous + 1, low[author])
                row[author] = previous
            table.append(tuple(row))
    assert next(orders, None) is None
    return tuple(table)


def check(k: int, table: Table, *, minimal_bits: bool) -> None:
    """Check every mask, every strict inclusion and every possible byline."""
    bits = len(table).bit_length() - 1
    assert len(table) == 1 << bits
    if minimal_bits:
        assert (1 << (bits - 1)) < factorial(k) <= (1 << bits)
    seen: set[Row] = set()
    pairs = 0
    for mask, row in enumerate(table):
        assert len(row) == len(set(row)) == k and min(row) >= 0
        seen.add(tuple(sorted(range(k), key=row.__getitem__, reverse=True)))
        # Visit every proper submask exactly once, including zero.
        subset = mask
        while subset:
            subset = (subset - 1) & mask
            assert all(table[subset][i] <= row[i] for i in range(k))
            pairs += 1
    assert pairs == 3**bits - 2**bits
    assert seen == set(permutations(range(k)))
    largest = max(map(max, table))
    total = max(map(sum, table))
    increase = total - sum(table[0])
    assert largest == max(table[-1]) == 3 * k - 4
    assert total == sum(table[-1]) == comb(k, 2) + k * (2 * k - 3)
    assert increase == k * (2 * k - 3)
    name = "Minimal bits" if minimal_bits else "Middle layer"
    print(
        f"{name}, k={k}: bits={bits}, masks={len(table):,}, "
        f"strict inclusions={pairs:,}, orders={len(seen)}, "
        f"max score={largest}, max total={total}, increase={increase}."
    )


def test_shapley() -> None:
    """Average the marginal contributions over both possible arrival orders."""
    for fallback in (0, 1):
        # Coalition masks 0, 1, 2, 3 mean nobody, AI, editor, both.
        value = (0, 2, 1 + 2 * fallback, 3)
        gains = [0, 0]
        for order in permutations(range(2)):
            coalition = 0
            for author in order:
                enlarged = coalition | (1 << author)
                gains[author] += value[enlarged] - value[coalition]
                coalition = enlarged
        ai, editor = (Fraction(gain, 2) for gain in gains)
        assert ai == Fraction(2 - fallback)
        assert editor == Fraction(1 + fallback)
        assert ai + editor == value[-1]
        print(f"Shapley, F={fallback}: AI {ai}, editor {editor}.")


def test_rankings() -> None:
    check(2, decode("01 21"), minimal_bits=True)
    check(3, decode(THREE), minimal_bits=True)
    check(4, decode(FOUR), minimal_bits=True)
    for size in range(3, 7):
        check(size, middle_layer(size), minimal_bits=False)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O or -OO.")
    test_shapley()
    test_rankings()
    print("All finite score checks passed.")
