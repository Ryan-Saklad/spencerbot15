"""Integer checks for the closest strict byline in Who's on First?"""

from collections import Counter
from math import comb, lcm


def restricted(k: int) -> int:
    lower = (k + 3) // 4
    weight = (k - 1) * comb(k - 2, lower - 1)
    joint = weight
    for size in range(lower + 1, k // 2 + 1):
        weight, residue = divmod(weight * (k - size), size - 1)
        assert residue == 0
        joint = lcm(joint, weight)
    return joint


def main() -> None:
    for k in range(113, 117):
        supply = comb(k - 2, (k + 3) // 4 - 1)
        excluded = (5 * k**4 + 8 * k) * 2 ** (k // 2)
        assert supply > excluded
        print(k, "surplus", supply - excluded)
    grid = lcm(*range(1, 112))
    for k in range(113, 1025):
        grid = lcm(grid, k - 1)
        assert restricted(k) == grid
    print("Restricted denominator verified for 113 through 1024.")
    # The score of author i, in increasing order, is 1/k + (2i-k+1)/(2L).
    # k = 1024 divides 10**d at every reported precision.
    k = 1024
    for d, groups in enumerate((1, 3, 15, 135, 1024), start=441):
        unit = 10**d
        counts: Counter[int] = Counter()
        for i in range(k):
            q, rem = divmod((2 * i - k + 1) * unit, 2 * grid)
            assert rem != grid
            counts[q + (rem > grid)] += 1
        assert len(counts) == groups
        print(d, "places", groups, "distinct shares")
        if d == 442:
            assert counts == {-1: 133, 0: 758, 1: 133}
            print("Group sizes", *counts.values())


if __name__ == "__main__":
    main()
