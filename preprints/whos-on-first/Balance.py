"""Finite arithmetic of the balanced-count obstruction at 1,024 authors."""

from collections.abc import Iterator
from itertools import product
from math import comb, prod


def partitions(n: int, limit: int) -> Iterator[tuple[int, ...]]:
    """Enumerate nonincreasing parts of size at least two."""
    if n == 0:
        yield ()
    for i in range(2, min(limit, n) + 1):
        for tail in partitions(n - i, i):
            yield (i, *tail)


def capacity(ns: tuple[int, ...], ds: tuple[int, ...]) -> int:
    """Combine the gap count and the one-class fibre bounds."""
    sizes = [comb(n, d) for n, d in zip(ns, ds, strict=True)]
    bound = (1 + prod(2 * d + 1 for d in ds)) // 2
    for n, d, size in zip(ns, ds, sizes, strict=True):
        fibre = 2 if (n, d) == (4, 2) else d + 1
        bound = min(bound, fibre * (prod(sizes) // size))
    return bound


def best(n: int) -> int:
    return max(
        capacity(ns, ds)
        for ns in partitions(n, n)
        for ds in product(*(range(1, i // 2 + 1) for i in ns))
    )


def test_balanced() -> None:
    assert all(best(n) < 1024 for n in range(2, 20))


if __name__ == "__main__":
    for n in range(2, 20):
        print(n, best(n))
    test_balanced()
