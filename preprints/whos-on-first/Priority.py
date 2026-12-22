"""Check the balanced-mailing denominators and the nine-coin priority law."""

from fractions import Fraction
from math import perm


def value(t: int, r: int) -> Fraction:
    """Evaluate the winning-placement count from the last mailing back."""
    small, large = divmod(t, r)
    x = pairs = count = 0
    for i in reversed(range(r)):
        b = small + int(i < large)
        count += b * (x + 2) * ((x + 1) * (b + x - 1) - 2 * pairs)
        pairs += b * (b - 1) // 2
        x += b
    assert x == t
    return Fraction(count, perm(t + 2, 4))


def main() -> None:
    values = [value(511, r) for r in range(1, 512)]
    assert values[0] == Fraction(1, 131328)
    assert values[1] == Fraction(4243711, 67108608)
    assert values[-2] == Fraction(65663, 262656)
    assert values[-1] == Fraction(1, 4)
    powers = [
        r for r, x in enumerate(values, 1) if x.denominator & (x.denominator - 1) == 0
    ]
    assert powers == [511]
    print("Mailing allowances with dyadic optimum:", *powers)
    print("510 mailings:", values[-2])
    print("511 mailings:", values[-1])

    # One truth table per nonzero mask. Bits denote seeds 0 through 511.
    masks = [
        sum(((seed & i).bit_count() % 2) << seed for seed in range(512))
        for i in range(1, 512)
    ]
    assert all(a.bit_count() == 256 for a in masks)
    assert all(
        (a & b).bit_count() == 128 for j, a in enumerate(masks) for b in masks[:j]
    )
    assert (
        len(
            {
                tuple((seed & i).bit_count() % 2 for i in range(1, 512))
                for seed in range(512)
            }
        )
        == 512
    )
    print("512 distinct priority orders and 130,305 independent bit pairs.")


if __name__ == "__main__":
    main()
