"""Finite records, coin costs, overlap checks and plotted information, exactly."""

from collections.abc import Iterator
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path

type Channel = tuple[tuple[Q, ...], ...]


def weights(K: int) -> tuple[Q, ...]:
    """Last cell contains every T >= K."""
    return tuple(Q(1, 2 ** (t + 1)) for t in range(K)) + (Q(1, 2**K),)


def retention(channel: Channel) -> tuple[Q, ...]:
    K = len(channel) - 1
    w = weights(K)
    assert sum(w) == 1 and all(sum(row) == 1 and min(row) >= 0 for row in channel)
    answer = [Q(0)] * (K + 1)
    for column in zip(*channel, strict=True):
        v = tuple(a * b for a, b in zip(column, w, strict=True))
        p = sum(v, Q(0))
        if p == 0:
            continue
        for h in range(K + 1):
            mass = sum(v[h:], Q(0))
            term = mass**2 * 2**h / p
            assert term <= min(2**h * p, Q(1, 2**h) / p)
            answer[h] += term
    assert all(Q(1, 2**h) <= score <= 1 for h, score in enumerate(answer))
    return tuple(answer)


def channel(bits: tuple[Q, ...]) -> Channel:
    return tuple((x, 1 - x) for x in bits)


def threshold(K: int, p: Q) -> Channel:
    """Clerk marks the largest times first, splitting an atom if needed."""
    w = weights(K)
    return channel(
        tuple(
            max(Q(0), min(Q(1), (p - sum(w[t + 1 :], Q(0))) / w[t]))
            for t in range(K + 1)
        )
    )


def one_bit(K: int) -> Iterator[Channel]:
    for bits in product((Q(0), Q(1)), repeat=K + 1):
        yield channel(bits)


def trial() -> None:
    cases = 0
    for K in range(1, 9):
        w = weights(K)
        for L in one_bit(K):
            p = sum((weight * row[0] for row, weight in zip(L, w, strict=True)), Q(0))
            score = retention(L)
            opt = retention(threshold(K, min(p, 1 - p)))
            assert all(x <= y for x, y in zip(score, opt, strict=True))
            cases += 1
    print("Binary tables dominated at every deadline by the upper-tail test", cases)


def plot() -> str:
    with localcontext() as ctx:
        ctx.prec = 36
        values = retention(threshold(24, Q(1, 2**16)))
        entries = [
            f"({h},{(Decimal(v.denominator) / Decimal(v.numerator)).ln() / Decimal(2).ln():.5f})"
            for h, v in enumerate(values)
        ]
    return r"\def\clockline{" + " ".join(entries) + "}"


def root_sign(x: Q) -> Q:
    return 254 * x * x + 65537 * x - 2**24


def rule(R: Q) -> tuple[Q, ...]:
    return tuple(
        (R - 158) / 2 if t == 22 else Q(int(t in (16, 19, 20, 21) or t >= 23))
        for t in range(25)
    )


def optimum() -> None:
    N = 2**24
    disc = 65537**2 + 4 * 254 * N
    assert isqrt(disc) ** 2 < disc < (isqrt(disc) + 1) ** 2
    print("Irrationality", isqrt(disc), disc, isqrt(disc) + 1)
    lo, hi = Q(158), Q(159)
    for _ in range(140):
        y = (lo + hi) / 2
        if root_sign(y) > 0:
            hi = y
        else:
            lo = y
    assert root_sign(lo) < 0 < root_sign(hi)
    w = weights(24)
    coins = rule(lo)
    assert sum(a * b for a, b in zip(w, coins, strict=True)) == lo / N
    for h in range(1, 25):
        m = 2 ** (24 - h)
        if h <= 16:
            # Joint upper envelope at deadline h. At h=8 equality
            # reduces to the defining polynomial, verified identically.
            if h == 8:
                assert N // m - 2 == 254 and m + 1 == 65537
            else:
                assert (N // m - 2) * lo**2 + (m + 1) * lo - N > 0
        else:
            c = N * sum(w[t] * coins[t] for t in range(h, 25))
            assert c * c >= m
            assert (c * c == m) == (h == 24)
    # Independent evaluation of all 24 deadlines just below and above the root.
    for R in (lo, hi):
        vals = retention(channel(rule(R)))
        assert min(vals) == min(vals[8], vals[24])
        assert vals[24] == 1 / R
        assert (vals[8] < vals[24]) == (R == lo)
        assert vals[8] == retention(threshold(24, R / N))[8]
    # With only one randomized site at stream length 23, all possible
    # unconditional mark masses lie in [odd,even] in units of 1/N.
    assert all(not (j <= lo <= j + 1) for j in range(1, 160, 2))
    print(f"R={float(lo):.12f} mark at 22={float((lo - 158) / 2):.12f}")
    print("Binding deadlines", 8, 24)
    print("Minimum expected private fair tosses per record", 2 * w[22])


def digits() -> None:
    # Certify the digit counts by geometric bounds on the log series.
    def log_bounds(x: int) -> tuple[Q, Q]:
        v = Q(x - 1, x + 1)
        p = sum((2 * v ** (2 * j + 1) / (2 * j + 1) for j in range(100)), Q(0))
        return p, p + 2 * v**201 / (201 * (1 - v * v))

    a, b = log_bounds(2)
    c, d = log_bounds(10)
    for exponent in (47176870, 2 * 47176870):
        low = exponent * a // d + 1
        assert low == exponent * b // c + 1
        print(f"digits(2^{exponent})", low)


def main() -> None:
    trial()
    optimum()
    digits()
    assert plot() in Path(__file__).with_name("sorry-cant-refuse.tex").read_text()
    print("Clock plot and two-bit unary mean verified")
    # Finite partial sums plus the exact residual from the geometric law.
    for k in range(1, 80):
        assert sum(Q(i + 1, 2 ** (i + 1)) for i in range(k)) + Q(k + 2, 2**k) == 2


if __name__ == "__main__":
    main()
