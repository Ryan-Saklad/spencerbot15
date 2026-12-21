"""Check finite query and discrepancy bounds without sampling or remote packages.

Also compare the success recurrence with an independent state-vector evolution
on a smaller instance. The latter enumerates every prefix-count profile, with
multiplicities. Finite arithmetic does not prove a general query lower bound.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path


def chebyshev(order: int, x: Q) -> Q:
    """Double-angle recursion computes T_order in logarithmic depth."""
    if order == 0:
        return Q(1)
    if order == 1:
        return x
    q = order // 2
    z = chebyshev(q, x)
    if order % 2 == 0:
        return 2 * z * z - 1
    return 2 * z * chebyshev(q + 1, x) - x


def amplified(round_size: int, p: Q) -> Q:
    # H_l(v) = (1-T_l(1-2v))/2.
    assert 0 <= p <= 1 and round_size % 2 == 1
    return (1 - chebyshev(round_size, 1 - 2 * p)) / 2


def finite() -> None:
    k = 24
    b = 2 ** (k - 1)
    cuts = (10, 14, 18)
    l = 161
    assert 3 ** (len(cuts) - 1) < k <= 3 ** len(cuts)
    lam2 = Q(9 ** len(cuts), b)
    assert (l - 1) ** 2 * lam2 < Q(9, 4) < (l + 1) ** 2 * lam2
    # Irregular means > 3 E N, and e^2/27 < 1/3.
    assert [b >> s for s in cuts] == [8192, 512, 32]
    bad = Q(1, 3**31)
    assert sum(Q(1, 3 ** (b >> s)) for s in cuts) <= bad
    # Alternating lower bound. The ratio of successive absolute terms
    # is <= (b-1)/(2b).
    unique = sum(Q((-1) ** j * comb(b - 1, j), 2 * (2 * b) ** j) for j in range(4))
    assert unique > Q(3, 10)
    geom = Q(1, 2**6 * (16 - 9))
    assert geom == Q(1, 448)
    z = sum(Q(9**j, 2**s) for j, s in enumerate(cuts))
    assert z < geom and 4 * geom == Q(1, 112)
    assert Q(32, 3) * geom == Q(1, 42)
    left2 = l * l * lam2 * Q(111, 112) ** 2
    right2 = l * l * lam2 / (1 - lam2)
    assert Q(148, 100) ** 2 < left2 < right2 < Q(151, 100) ** 2
    # These arguments are below pi/2, so the odd-angle polynomial
    # is increasing. Verify the endpoints by exact Chebyshev evaluation.
    endpoint = amplified(l, lam2 * Q(111, 112) ** 2)
    assert endpoint > Q(99, 100)
    assert (unique - bad) * endpoint > Q(1, 4)
    # l^2 is a global derivative bound.
    discrepancy = (l * l * lam2) * (1 + Q(1, 42)) / (4 * b) + bad / 2
    assert discrepancy < Q(7, 10**8)
    stages: list[int] = []
    cost = 0
    for s in cuts:
        cost = 3 * (cost + 2 * s)
        stages.append(cost)
    assert stages == [60, 264, 900]
    upper = l * (cost + 2 * k)
    lower = b // 4
    assert (upper, lower) == (152628, 2097152)
    ms = Path(__file__).with_name("sorry-cant-refuse.tex").read_text()
    for value in [b, upper, lower]:
        assert f"{value:,}".replace(",", "{,}") in ms
    print(f"k={k}, b={b:,}, ordinary bits={k * b:,}, marks in expectation=1/2")
    print(f"Prob(unique mark) >= {unique} > 3/10")
    print(f"Pre-thinning mean strictly exceeds 1/4 (endpoint {float(endpoint):.8f}).")
    print(f"D <= {discrepancy} < 7/10^8")
    print(
        f"Quantum upper {upper:,} worst case. Classical lower {lower:,} in expectation."
    )


def recurrence(profile: tuple[int, ...], odd: int) -> Q:
    """Input counts from the first failed checkpoint through a full mark."""
    b = sum(profile)
    prob = Q(1, b)
    for j in range(1, len(profile) - 1):
        prob *= (3 - 4 * sum(profile[j:]) * prob) ** 2
    return amplified(odd, profile[-1] * prob)


def reflect(profile: tuple[int, ...], odd: int) -> Q:
    """Work with rational amplitudes scaled by sqrt(b). Each address has
    a fixed history. Start from b equal amplitudes, mark the requested
    surviving histories with a sign flip, then reflect around the original
    state of that stage. This does not call either probability recurrence.
    """
    b = sum(profile)
    values = [stage for stage, c in enumerate(profile) for _ in range(c)]
    psi = [Q(1)] * b
    for j in range(1, len(profile)):
        base = psi.copy()
        for _ in range(1 if j < len(profile) - 1 else (odd - 1) // 2):
            flip = [-x if s >= j else x for x, s in zip(psi, values, strict=True)]
            dot = sum((a * x for a, x in zip(base, flip, strict=True)), Q(0)) / b
            psi = [2 * dot * a - x for a, x in zip(base, flip, strict=True)]
            assert sum(t * t for t in psi) == b
    return (
        Q(
            sum(
                (
                    a * a
                    for a, s in zip(psi, values, strict=True)
                    if s == len(profile) - 1
                ),
                Q(0),
            )
        )
        / b
    )


def histogram(b: int, counts: tuple[int, ...]) -> dict[tuple[int, ...], int]:
    hist: dict[tuple[int, ...], int] = {}
    for init in product(range(b + 1), repeat=len(counts) - 1):
        if sum(init) > b:
            continue
        h = (*init, b - sum(init))
        mult = factorial(b)
        for n in h:
            mult //= factorial(n)
        for c, n in zip(counts, h, strict=True):
            mult *= c**n
        hist[h] = mult
    assert sum(hist.values()) == sum(counts) ** b
    return hist


def stage_of(x: int, k: int, cuts: tuple[int, ...]) -> int:
    return sum(x >> (k - j) == (1 << j) - 1 for j in (*cuts, k))


def add_stage(hist: tuple[int, ...], idx: int) -> tuple[int, ...]:
    return tuple(n + int(j == idx) for j, n in enumerate(hist))


def small() -> None:
    # Small exhaustive check of the formulas with shorter cutoffs, not
    # the large-k performance estimate. Include a zero at the first bit.
    k = 4
    b = 8
    cuts = (2, 3)
    c = [stage_of(x, k, cuts) for x in range(1 << k)]
    counts = tuple(c.count(j) for j in range(len(cuts) + 2))
    hist = histogram(b, counts)
    assert sum(hist.values()) == 2**32
    reduced = histogram(b - 1, counts)
    for odd in (1, 3, 5, 11):
        model = {h: recurrence(h, odd) for h in hist}
        for h, y in model.items():
            assert y == reflect(h, odd)
            if h[-1] == 0:
                assert y == 0
        mean = sum((hist[h] * p for h, p in model.items()), Q(0)) / (1 << (k * b))
        worst = Q(0)
        for i in range(k):
            delta = Q(0)
            for state, num in reduced.items():
                for x, s in enumerate(c):
                    p0 = model[add_stage(state, s)]
                    p1 = model[add_stage(state, c[x ^ (1 << i)])]
                    delta += num * abs(p0 - p1)
            worst = max(worst, delta / (4 << 32))
        assert 0 <= mean <= 1 and 0 <= worst <= Q(1, 4)
        print(
            f"small l={odd:2}: {len(hist)} profiles for 2^32 files; mean={float(mean):.8f}, D={float(worst):.8f}"
        )


if __name__ == "__main__":
    finite()
    small()
