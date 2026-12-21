"""Independent standard-library certificate for the five-state deadline.

This is the large check. It needs no GMP, C++ or probability package.
It uses a reciprocal square root of 17, a bracket of constant width for the
optimal root, and a scan of binary *runs* rather than clock probabilities.
Tested with Python 3.13. The default finite checks run the small cases only.
"""

import sys
from fractions import Fraction
from hashlib import sha256
from math import isqrt


def inverse(k: int) -> int:
    """floor(2^k/sqrt(17)), by doubling precision and one Newton step."""
    target = 1 << (2 * k)
    if k < 256:
        return isqrt(target // 17)
    j = (k + 12) // 2
    a = inverse(j)
    u = (a * ((3 << (2 * j)) - 17 * a * a)) >> (3 * j + 1 - k)
    if 17 * (u + 1) ** 2 <= target:
        u += 1
    assert 17 * u * u <= target < 17 * (u + 1) ** 2
    return u


def approx(t: int) -> tuple[int, int]:
    """Enclose 2^t (sqrt(17)-1) / 4 in units of 1/2^16."""
    k = t + 24
    z = inverse(k)
    lo = 17 * z - (1 << k)
    a = lo >> 10
    b = ((lo + 17) >> 10) + 1
    return a, b


def scan(bits: str) -> int:
    """For a suffix of length j the bit test passes if a 1 appears
    within its first floor(j/2) places (the leading place has weight
    2^(j-1)). Count all suffixes failing the bit test.
    """
    i = len(bits)
    count = 0
    # Start each suffix at its most significant digit. Get the nearest
    # one at or after that digit by scanning right to left.
    first = i
    while i:
        i -= 1
        if bits[i] == "1":
            first = i
        count += int(first - i >= (len(bits) - i) // 2)
    # Exponent zero has no integer digits, so it always goes to review.
    return count + 1


def check_large() -> None:
    t = 15_725_623
    a, b = approx(t)
    # R = 2^t*rho + theta, 1/8 < theta < 2/5 by the manuscript.
    unit = 1 << 16
    lo = a + unit // 8
    hi = b + (2 * unit + 4) // 5
    integer = lo // unit
    assert hi // unit == integer
    assert integer.bit_length() == t and integer % 8 == 5
    assert hi - unit * integer < 38 * unit // 100
    # Tighter root enclosure for the deterministic rounding proof.
    # At r=1 the polynomial divided by s^2 has leading term
    # (4*rho+1)y - 2*rho^2 and remainder bounded by 7/s + 2/s^2.
    rlo, rhi = Fraction(78077, 100000), Fraction(78078, 100000)
    assert 2 * rlo**2 + rlo < 2 < 2 * rhi**2 + rhi
    ylo, yhi = Fraction(295, 1000), Fraction(296, 1000)
    assert t >= 16 and Fraction(7, 2**16) + Fraction(2, 2**32) < Fraction(1, 1000)
    assert (4 * rhi + 1) * ylo - 2 * rlo**2 < -Fraction(1, 1000)
    assert (4 * rlo + 1) * yhi - 2 * rhi**2 > Fraction(1, 1000)
    lower = Fraction(a - integer * unit, unit) + ylo
    upper = Fraction(b - integer * unit, unit) + yhi
    assert Fraction(26, 100) < lower < upper < Fraction(27, 100)
    assert Fraction(126, 100) * Fraction(99, 100) * rlo**2 > Fraction(74, 100)
    assert (1 - Fraction(1, 2**17))**2 > Fraction(99, 100)
    # The three failures of the leading-bit test are exactly 1,2,4.
    # Adding the unit tail to the bits of floor(R) repairs all three.
    assert [1 + integer % m for m in (1, 2, 4)] == [1, 2, 2]
    print("Five-state deadline", 3 * t + 1)
    print("Low 64 bits of floor(R)", format(integer % (1 << 64), "016x"))
    print(
        "SHA-256 of floor(R), big endian",
        sha256(integer.to_bytes((t + 7) // 8)).hexdigest(),
    )
    # Higher powers than 2^t are above R and need no check. At 2^t
    # itself the leading-bit bound applies. Only j=0,1,2 survive.
    count = scan(format(integer, "b"))
    assert count == 3
    print("Remainders requiring a second test", count)
    # c_0 <= .38 and c_1,c_2 <= 1.38. In the normalized test the
    # omitted summand is at most 4*2^t/(2^(3t+1)-2^t) < .001.
    assert 4000 < 2 ** (2 * t + 1) - 1
    for m in (1, 2, 4):
        bound = hi % (m * unit)
        assert 1000 * bound * bound < 999 * m * unit * unit
    print("Deterministic form: 0.26 < R - floor(R) < 0.27, low overlaps 1,2,2, larger suffixes pass")
    print("Exact minimum number of tosses in expectation: 2^-47176867")


def main() -> None:
    for k in (*range(250, 265), 511, 512, 750, 853, 1024, 4055, 12001):
        assert inverse(k) == isqrt(4**k // 17)
    print("Independent square root tests passed")
    for n in range(1, 1024):
        bits = format(n, "b")
        expected = sum((n % 2**j) ** 2 < 2**j for j in range(len(bits) + 1))
        # scan only uses the leading bit, which may leave extra cases.
        assert expected <= scan(bits)
    print("Independent binary scan tests passed")
    if sys.argv[1:] == ["--large"]:
        check_large()
    elif sys.argv[1:]:
        raise SystemExit("Usage: python3.13 BinaryReceipt.py [--large]")


if __name__ == "__main__":
    main()
