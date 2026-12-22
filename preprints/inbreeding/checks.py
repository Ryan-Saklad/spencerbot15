"""Exact and outward-rounded checks for Does Inbreeding Make Language Models Sterile?

Run with Python 3.13 or later. Only the standard library is needed.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from typing import Literal

type Rule = Literal["within", "across"]
type Rows = tuple[tuple[int, ...], ...]
type State = tuple[int, int]
type Matrix = tuple[tuple[F, ...], ...]
type Interval = tuple[int, int]

STATES = tuple(product(range(3), repeat=2))
RULES: tuple[Rule, ...] = ("within", "across")
UNIT = 10**84


def transition(rule: Rule, loss: F, deviation: F = F()) -> Matrix:
    if deviation:
        return noisy_transition(rule, loss, deviation)
    return clean_transition(rule, loss)


def clean_transition(rule: Rule, loss: F) -> Matrix:
    """Enumerate all 16 possible four-child outcomes for one skill."""
    rows: list[tuple[F, ...]] = []
    for i, j in STATES:
        p, q = 1 - loss**i, 1 - loss**j
        row = [F() for _ in STATES]
        for a, b, c, d in product(range(2), repeat=4):
            counts = (a + b, c + d) if rule == "within" else (a + c, b + d)
            r = (
                p ** (a + b)
                * (1 - p) ** (2 - a - b)
                * q ** (c + d)
                * (1 - q) ** (2 - c - d)
            )
            row[STATES.index(counts)] += r
        assert sum(row) == 1 and min(row) >= 0
        rows.append(tuple(row))
    return tuple(rows)


def round_to_grid(p: F, up: bool) -> int:
    n, d = p.numerator * UNIT, p.denominator
    return (n + (d - 1 if up else 0)) // d


def compose(a: Rows, b: Rows, up: bool) -> Rows:
    """Multiply nonnegative probability matrices with directed rounding."""
    z = UNIT - 1 if up else 0
    cols = tuple(zip(*b, strict=True))
    return tuple(
        tuple(
            min(UNIT, (sum(x * y for x, y in zip(row, col, strict=True)) + z) // UNIT)
            for col in cols
        )
        for row in a
    )


def ipower(a: int, n: int, up: bool) -> int:
    z = UNIT - 1 if up else 0
    x = UNIT
    while n:
        if n % 2:
            x = (a * x + z) // UNIT
        a = (a * a + z) // UNIT
        n //= 2
    return x


class Survival:
    def __init__(
        self, rule: Rule, loss: F, skills: int, deviation: F = F(), shock: F = F()
    ) -> None:
        assert 0 <= shock <= 1 and skills > 0
        self.skills = skills
        self.shock = shock
        matrix = transition(rule, loss, deviation)
        if deviation:
            matrix = (tuple(F(i == 0) for i in range(9)),) + matrix[1:]
        self.steps: dict[bool, list[Rows]] = {}
        for up in (False, True):
            self.steps[up] = [
                tuple(tuple(round_to_grid(p, up) for p in row) for row in matrix)
            ]

    def bound(self, t: int, up: bool) -> int:
        assert t >= 0
        horizon = t
        row: Rows = ((0,) * (len(STATES) - 1) + (UNIT,),)
        k = 0
        powers = self.steps[up]
        while t:
            if k == len(powers):
                powers.append(compose(powers[-1], powers[-1], up))
            if t % 2:
                row = compose(row, powers[k], up)
            t //= 2
            k += 1
        independent = ipower(min(UNIT, sum(row[0][1:])), self.skills, up)
        if not self.shock:
            return independent
        healthy = ipower(round_to_grid(1 - self.shock, up), self.skills * horizon, up)
        return (independent * healthy + (UNIT - 1 if up else 0)) // UNIT

    def interval(self, t: int) -> Interval:
        a, b = self.bound(t, False), self.bound(t, True)
        assert 0 <= a <= b <= UNIT
        return a, b

    def median(self) -> int:
        """Least t with Pr(first sterile cohort > t) <= 1/2."""

        def early(t: int) -> bool:
            a, b = self.interval(t)
            assert 2 * a > UNIT or 2 * b <= UNIT
            return 2 * a > UNIT

        a, b = 0, 1
        while early(b):
            a, b = b, 2 * b
        while a + 1 < b:
            m = (a + b) // 2
            if early(m):
                a = m
            else:
                b = m
        assert early(b - 1) and not early(b)
        return b


def bracket(bounds: Interval, digits: int = 16) -> str:
    a, b = bounds
    factor = 10**digits

    def show(n: int) -> str:
        return f"{n // factor}.{n % factor:0{digits}d}"

    return f"[{show(a * factor // UNIT)}, {show((b * factor + UNIT - 1) // UNIT)}]"


def medians() -> None:
    for loss in (F(1, 10), F(1, 20), F(1, 50), F(1, 100), F(1, 1000)):
        for r in RULES:
            s = Survival(r, loss, 10_000)
            m = s.median()
            print(
                loss, r, m, bracket(s.interval(m - 1), 26), bracket(s.interval(m), 26)
            )


def exports(i: int, j: int, e: F) -> F:
    return sum(
        (
            comb(i, a)
            * comb(2 - i, j - a)
            * (1 - e) ** (a + 2 - i - j + a)
            * e ** (i - a + j - a)
            for a in range(i + 1)
            if 0 <= j - a <= 2 - i
        ),
        F(),
    )


def noisy_transition(rule: Rule, loss: F, e: F) -> Matrix:
    k = clean_transition(rule, loss)
    x = tuple(tuple(exports(i, j, e) for j in range(3)) for i in range(3))
    assert all(sum(t) == 1 for t in x)
    return tuple(
        tuple(
            sum((x[i][a] * x[j][b] * k[z][t] for z, (a, b) in enumerate(STATES)), F())
            for t in range(9)
        )
        for i, j in STATES
    )


def sampling() -> None:
    for e in (F(1, 20000), F(1, 10000)):
        for r in RULES:
            s = Survival(r, F(1, 100), 10000, e)
            m = s.median()
            print(e, r, m, bracket(s.interval(m - 1), 19), bracket(s.interval(m), 19))


def balanced(m: int) -> int:
    vals = [1]
    for i in range(1, m + 1):
        n = max(0, 2 * i - m)
        vals.append(sum(comb(n, j) * vals[j] for j in range(min(m, n + 1))))
    return vals[-1]


def cuts(m: int) -> tuple[int, ...]:
    """De Bruijn pedigree. Index by m minus number of double losses."""
    assert m >= 2 and m & (m - 1) == 0
    full = (1 << m) - 1

    @cache
    def paths(s: int) -> Counter[int]:
        if s == 0:
            return Counter({0: 1})
        available = 0
        for i in range(m // 2):
            if s >> i & 1 and s >> (i + m // 2) & 1:
                available |= 3 << (2 * i)
        t = available
        sums: Counter[int] = Counter()
        while True:
            if t != full:
                blocked = sum(
                    (s >> i & 1) for i in range(m) if t >> (2 * i % m) & 3 == 0
                )
                for k, v in paths(t).items():
                    sums[k + blocked] += v
            if t == 0:
                break
            t = (t - 1) & available
        return sums

    return tuple(paths(full)[m - k] for k in range(m))


def expected_time(rule: Rule, loss: F, deviation: F) -> F:
    """Exact mean for one skill, by rational elimination on the transient states."""
    p = noisy_transition(rule, loss, deviation)
    a = [[F(i == j) - p[i][j] for j in range(1, 9)] + [F(1)] for i in range(1, 9)]
    for i in range(8):
        assert a[i][i] > 0
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(8):
            if i != j:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i], strict=True)]
    assert all(row[-1] > 0 for row in a)
    return a[-1][-1]


def exchange() -> None:
    r = F(1, 10)
    kw, kx = transition("within", r), transition("across", r)
    f = [F(i > 0) for i in range(9)]
    for _ in range(6):
        for h, (i, j) in enumerate(STATES):
            delta = sum(
                ((a - b) * v for a, b, v in zip(kx[h], kw[h], f, strict=True)), F()
            )
            assert delta == (r**j - r**i) ** 2 * (f[4] - f[6])
        f = [sum((a * v for a, v in zip(row, f, strict=True)), F()) for row in kx]
        assert f[4] >= f[6]


def registry() -> None:
    n, d, q = 1000, 10_000, F(1, 20)
    pair = comb(n, 2) * (1 - q**2) ** d
    assert pair < F(6724, 10**9)
    per = round_to_grid(1 - q**3, False)
    good = ipower(per, d, False)
    no_triple = F(ipower(UNIT - good, n // 3, True), UNIT)
    assert no_triple < F(153, 10**51)
    assert 1 - pair - no_triple > F(99999327, 10**8)
    assert F(109, 1000) ** 2 > F(19, 100) ** 3
    print(
        "Success bound for pairs",
        bracket((round_to_grid(pair, False), round_to_grid(pair, True))),
    )
    print("Failure bound for triples", bracket((0, round_to_grid(no_triple, True)), 52))


def verify_counts() -> None:
    for m, c, a in [(2, 3, 3), (4, 33, 27), (8, 4323, 1611), (16, 76824033, 4052043)]:
        v = cuts(m)
        if m == 4:
            assert v == (3, 12, 14, 4)
        assert sum(v) == c and balanced(m) == a
        print(m, c, a)
    x = F(1, 100)
    rx = Survival("across", x, 10_000)
    assert rx.bound(20_064_165_677, False) * 10**15 > (5 * 10**14 + 309) * UNIT
    assert rx.bound(20_064_165_678, True) * 10**13 < (5 * 10**12 - 169) * UNIT
    assert 20_064_165_678 - 275_048 == 20_063_890_630


def verify_asymptotics() -> None:
    r = F(1, 10**10)
    for e in (F(), r**4, r**2 / 2, r**2, r):
        a = r * r + e
        A = a * (a + 2 * r**2)
        z = r * r / a
        mw = (3 * A + 2 * e) / (2 * A * A)
        mx = 1 / (a**4 * (3 + 12 * z + 14 * z * z + 4 * z**3))
        for rule, limit in zip(RULES, (mw, mx), strict=True):
            v = expected_time(rule, r, e)
            assert abs(v / limit - 1) < F(1, 10000)


def common_shocks() -> None:
    for shock, within, across in (
        (F(0), 275_048, 20_064_165_678),
        (F(33, 10**16), 275_046, 10_261_774_254),
        (F(1, 10**8), 6_928, 6_932),
    ):
        for a, m in zip(RULES, (within, across), strict=True):
            x = Survival(a, F(1, 100), 10_000, shock=shock)
            assert x.median() == m
            print("Common shock", a, shock, m)


if __name__ == "__main__":
    medians()
    common_shocks()
    sampling()
    exchange()
    verify_counts()
    registry()
    verify_asymptotics()
    print("All checks passed.")
