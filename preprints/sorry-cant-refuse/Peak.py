"""Exact polynomial certificates for the fourth-order optimum, Python 3.13.

All sign checks use rational Bernstein coefficients. Degree caps are stated
in the proof. Grid values reconstruct the polynomial, not a plot.
"""

from collections.abc import Callable, Sequence
from fractions import Fraction as Q
from math import comb, prod

type Curve = Callable[[Q, Q], Q]


def bernstein(values: Sequence[Q]) -> list[Q]:
    """Convert P(0),...,P(d) to coefficients on the Bernstein basis on [0,1]."""
    d = len(values) - 1
    ordinary = [Q(0)] * (d + 1)
    for i, value in enumerate(values):
        basis = [Q(1)]
        for j in range(d + 1):
            if j != i:
                row = [Q(0)] * (len(basis) + 1)
                for k, coefficient in enumerate(basis):
                    row[k] -= j * coefficient / (i - j)
                    row[k + 1] += coefficient / (i - j)
                basis = row
        ordinary = [a + b * value for a, b in zip(ordinary, basis, strict=True)]
    return [
        sum((ordinary[j] * comb(i, j) / comb(d, j) for j in range(i + 1)), Q(0))
        for i in range(d + 1)
    ]


def value(coeff: Sequence[Q], t: Q) -> Q:
    d = len(coeff) - 1
    return sum(
        (c * comb(d, i) * t**i * (1 - t) ** (d - i) for i, c in enumerate(coeff)), Q(0)
    )


def check(name: str, func: Curve, d: int, e: int = 0, zeros: int = 0) -> None:
    # The first polynomial argument is u=x/6. The second is v.
    ycoeff = [
        bernstein([func(Q(i, 6), Q(j)) for j in range(e + 1)]) for i in range(d + 1)
    ]
    coeff = [bernstein(c) for c in zip(*ycoeff, strict=True)]
    for x in (Q(0), Q(1, 5), Q(2, 3), Q(1), Q(-2)):
        for v in (Q(0), Q(1, 2), Q(1), Q(3)):
            assert value([value(row, x) for row in coeff], v) == func(x / 6, v)
    positive = [b for row in coeff for b in row[zeros:]]
    assert all(all(a == 0 for a in row[:zeros]) for row in coeff)
    print(name, d, e, zeros, min(positive))
    assert min(positive) > 0


def cubic(u: Q, y: Q) -> Q:
    return (
        (1 - u) * (1 - 2 * u) * (1 - 3 * u) * y**3
        - 5 * (1 - u) * (1 - 2 * u) * y**2
        + 12 * (1 - u) * y
        - 12
    )


def left(u: Q, y: Q) -> Q:
    return (
        (1 - u)
        * (1 - 2 * u)
        * y**3
        * (10 - (8 - 20 * u) * y + (1 - 3 * u) * (3 - 10 * u) * y**2)
        / 120
    )


def right(u: Q, y: Q) -> Q:
    return y * (
        1
        - 4 * y / 5
        + 3 * (1 - u) * y**2 / 10
        - (1 - u) * (1 - 2 * u) * y**3 / 15
        + (1 - u) * (1 - 2 * u) * (1 - 3 * u) * y**4 / 120
    )


def fall(u: Q, v: Q) -> Q:
    y = 2 + v * (Q(1, 5) + 5 * u)
    return -(
        1
        - 8 * y / 5
        + 9 * (1 - u) * y**2 / 10
        - 4 * (1 - u) * (1 - 2 * u) * y**3 / 15
        + (1 - u) * (1 - 2 * u) * (1 - 3 * u) * y**4 / 24
    )


def tail(u: Q, _v: Q) -> Q:
    y = Q(11, 5) + 5 * u
    return (
        left(u, 2 + 3 * u) * ((1 - u * y) ** 2 + y * (1 - u * y) + (1 - u) * y * y / 2)
        - y * (1 - u * y) ** 2
    )


def dual_check() -> None:
    """Verify all low-degree expectation identities by unisolvent grids."""
    for ui in range(7):
        u = Q(ui, 10)
        for yi in range(6):
            y = Q(yi, 2)
            a = 1 - u
            b = a * (1 - 2 * u)
            c = b * (1 - 3 * u)
            w = [
                1 - y + a * y**2 / 2 - 3 * b * y**3 / 20 + c * y**4 / 40,
                -y * cubic(u, y) / 12,
                a * y * y / 2 - b * y**3 / 3 + c * y**4 / 12,
                b * y**3 / 12 - c * y**4 / 24,
                -b * y**3 / 60 + c * y**4 / 60,
            ]
            nodes = (0, 1, 2, 4, 5)
            for i in range(5):
                assert (
                    sum(
                        m * prod(x - j for j in range(i))
                        for m, x in zip(w, nodes, strict=True)
                    )
                    == prod(1 - j * u for j in range(i)) * y**i
                )
            assert y * w[0] - (1 - u * y) * w[1] == left(u, y)
            assert y * sum(
                m * prod(Q(j - x, j) for j in (2, 3, 4, 5))
                for m, x in zip(w, nodes, strict=True)
            ) == right(u, y)
    print("Lagrange identities verified")


def peak(n: int) -> None:
    u = Q(1, n)
    low = 2 + 3 * u
    high = 2 + 4 * u
    for _ in range(100):
        mid = (high + low) / 2
        if cubic(u, mid) > 0:
            high = mid
        else:
            low = mid
    assert cubic(u, low) < 0 < cubic(u, high)
    assert 0 < left(u, high) - left(u, low) < Q(1, 10**25)
    print(
        f"n={n} lambda={float(low):.12g} protected={float(low / n):.12g} max_gain={float(left(u, low) / n):.12g}"
    )


def main() -> None:
    dual_check()
    check("lower root", lambda u, _v: -cubic(u, 2 + 3 * u), 6, 0, 2)
    check("upper root", lambda u, _v: cubic(u, 2 + 4 * u), 6, 0, 1)
    check("decreasing", fall, 7, 4)
    check("tail", tail, 13)
    for n in (6, 10, 24, 100, 1000, 1_000_001):
        peak(n)


if __name__ == "__main__":
    main()
