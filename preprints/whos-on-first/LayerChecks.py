"""Verify two-layer author score certificates with Python 3.13 and its standard library.

LayerRanks.bin stores unsigned little-endian 16-bit indices for k=5,6,7,8.
Each index selects a permutation in lexicographic order, lowest score first.
Each block gives the full mask's order, then the orders for masks of weights
ceil(b/2)-1 and ceil(b/2), in increasing mask order across the two layers.
The verifier computes all integer scores and checks every covering edge.
"""

from collections.abc import Iterator
from itertools import permutations
from math import factorial
from pathlib import Path
from struct import iter_unpack

type Row = tuple[int, ...]


def check(k: int, codes: Iterator[int]) -> None:
    orders = list(permutations(range(k)))
    bits = (factorial(k) - 1).bit_length() + 1
    middle = (bits + 1) // 2
    base = tuple(range(k))
    final_order = orders[next(codes)]
    ceiling = tuple(2 * k - 3 + final_order.index(i) for i in base)
    table: list[Row] = []
    seen: set[Row] = set()
    edges = 0
    for mask in range(1 << bits):
        level = mask.bit_count()
        if level < middle - 1:
            scores = base
        elif level > middle:
            scores = ceiling
        else:
            order = orders[next(codes)]
            if level == middle - 1:
                # Least scores in this order that dominate the base.
                values = list(base)
                last = -1
                for i in order:
                    last = max(values[i], last + 1)
                    values[i] = last
            else:
                # Greatest scores in this order dominated by the ceiling.
                values = list(ceiling)
                last = max(ceiling) + 1
                for i in reversed(order):
                    last = min(values[i], last - 1)
                    values[i] = last
            scores = tuple(values)
        assert len(set(scores)) == k and min(scores) >= 0
        seen.add(tuple(sorted(base, key=scores.__getitem__, reverse=True)))
        previous = mask
        while previous:
            smaller = table[mask ^ (previous & -previous)]
            assert all(smaller[i] <= scores[i] for i in base)
            previous &= previous - 1
            edges += 1
        table.append(scores)
    assert seen == set(orders)
    assert edges == bits * (1 << (bits - 1))
    largest = max(map(max, table))
    added = sum(table[-1]) - sum(table[0])
    assert largest == 3 * k - 4
    assert added == k * (2 * k - 3)
    print(
        f"k={k}, bits={bits}, orders={len(seen):,}, edges={edges:,}, "
        f"max score={largest}, increase={added}."
    )


def test_layers() -> None:
    data = Path(__file__).with_name("LayerRanks.bin").read_bytes()
    codes = (entry[0] for entry in iter_unpack("<H", data))
    for k in range(5, 9):
        check(k, codes)
    assert next(codes, None) is None


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O or -OO.")
    test_layers()
