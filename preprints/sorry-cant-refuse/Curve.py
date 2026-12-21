"""Reconstruct the four-question audit plot from exact primal-dual certificates."""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import comb, log10
from pathlib import Path

from Moments import certify, solve

type Points = list[tuple[Q, Q]]


def fmt(z: Q) -> str:
    if not z:
        return "0"
    with localcontext() as ctx:
        ctx.prec = 25
        return f"{Decimal(z.numerator) / Decimal(z.denominator):.6f}".rstrip(
            "0"
        ).rstrip(".")


def tex(name: str, points: Points) -> str:
    coords = [f"({fmt(x)},{fmt(y)})" for x, y in points]
    return (
        "\\def\\"
        + name
        + "{%\n"
        + "\n".join(" ".join(coords[i : i + 7]) for i in range(0, len(coords), 7))
        + "}"
    )


def curves() -> str:
    direct: Points = [(Q(0), Q(0))]
    routed: Points = direct.copy()
    gains: Points = direct.copy()
    for i in sorted({Q(j, 400) for j in range(1, 241)} | {Q(233214, 1000000)}):
        p = 1 - i
        a, weights = solve(10, 4, p)
        m, low, gain = certify(10, 4, p, a, weights)
        assert gain + i * low == i * (m + i * low)
        direct.append((i, 100 * i * low))
        routed.append((i, 100 * (gain + i * low)))
        gains.append((i, 100 * gain))
    return "\n".join(
        [
            tex("directcurve", direct),
            tex("routedcurve", routed),
            tex("gaincurve", gains),
        ]
    )


def main() -> None:
    source = Path(__file__).with_name("sorry-cant-refuse.tex").read_text()
    assert curves() in source
    print(
        "Four-question plot: 241 certified interior points, plus the limiting origin."
    )
    for j in range(13):
        value = (comb(24, 12) * comb(12 + j, 12)) ** 0.5
        y = log10(value) - 3
        print(f"s={j:2} factor={value:.2f}")
        for sep in (",", "/"):
            key = f"{j}{sep}{y:.4f}".replace(sep + "0.", sep + ".")
            assert key in source, key


if __name__ == "__main__":
    main()
