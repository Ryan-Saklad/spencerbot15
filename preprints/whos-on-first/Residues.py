"""Necessary residue bounds for the 12-question first-place problem."""

from math import comb


def capacity(q: int, step: int, offset: int) -> int:
    """Ranked words distributed uniformly over a coset of Z/qZ."""
    bins = [0] * q
    for w in range(13):
        bins[w % q] += comb(12, w)
    coset = bins[offset::step]
    return len(coset) * min(coset)


def test_residues() -> None:
    assert 5120 - sum((5 - i) * comb(12, i) for i in range(5)) == 3934
    assert max(capacity(8, step, j) for step in (2, 4, 8) for j in range(step)) == 992
    assert max((1 + (12 - n) // 2) * 2**n for n in range(9)) == 768
    assert (
        max(
            2 * sum(comb(n, i) for i in range(4)) * (1 + (12 - n) // 2)
            + (n - 7) * 2 ** (12 - n)
            for n in range(9, 13)
        )
        == 716
    )
    assert max(2 ** (12 - n) * comb(n, n // 2) for n in range(9, 13)) == 1008


if __name__ == "__main__":
    test_residues()
    print("Nonmiddle coset capacity at most 992.")
    print("Middle cases bounded by 768, 716 and 1008.")
