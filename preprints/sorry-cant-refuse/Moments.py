"""Exact witnesses for the one-neighbor theorem. Python 3.13, no dependencies.

Search heuristics for the large example are untrusted. Each answer must pass
a complete integer/rational primal-dual check. For small parameters the
separate enumerator in Extremes.py solves the split conditional problems.
"""

from collections.abc import Iterator
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations
from math import comb, lcm, prod

type Basis = tuple[int, ...]
type Weights = tuple[Q, ...]


def numerators(n: int, k: int, p: Q) -> tuple[int, ...]:
    """Coefficients of E[g(Bin(n,p))] in g(0),...,g(k), scaled by den(p)^k.

    Newton differences give E[g]=sum_i choose(n,i)*p^i*D^i g(0).
    """
    a, b = p.numerator, p.denominator
    terms = tuple(comb(n, i) * a**i * b ** (k - i) for i in range(k + 1))
    return tuple(
        sum((-1) ** (i - j) * comb(i, j) * terms[i] for i in range(j, k + 1))
        for j in range(k + 1)
    )


def interpolate(nodes: Basis, point: int) -> Weights:
    """Weights for evaluation at one point, for degree len(nodes)-1."""
    return tuple(
        Q(
            prod(point - y for y in nodes if y != x),
            prod(x - y for y in nodes if y != x),
        )
        for x in nodes
    )


def masses(nodes: Basis, coeff: tuple[int, ...], den: int) -> Weights:
    """Interpolate the target expectation on distinct proposed nodes."""
    assert len(coeff) == len(set(nodes)) == len(nodes)
    return tuple(
        Q(
            sum(c * prod(i - y for y in nodes if y != x) for i, c in enumerate(coeff)),
            den * prod(x - y for y in nodes if y != x),
        )
        for x in nodes
    )


def moments_ok(n: int, k: int, p: Q, nodes: Basis, weights: Weights) -> bool:
    # Independent direct comparison using all factorial moments at a common scale.
    den = lcm(*(z.denominator for z in weights))
    scaled = [z.numerator * (den // z.denominator) for z in weights]
    return all(
        sum(w * comb(x, i) for w, x in zip(scaled, nodes, strict=True))
        * p.denominator**i
        == den * comb(n, i) * p.numerator**i
        for i in range(k + 1)
    )


def adjacent(a: Basis) -> bool:
    """The sign of the dual polynomial is certified without scanning n."""
    if len(a) % 2:
        if a[0] != 0:
            return False
        a = a[1:]
    return all(x + 1 == y for x, y in zip(a[::2], a[1::2], strict=True))


def bases(n: int, k: int) -> Iterator[Basis]:
    shift = k % 2
    for choices in combinations(range(shift, n - k // 2), k // 2):
        yield ((0,) if shift else ()) + tuple(
            x + i + b for i, x in enumerate(choices) for b in (0, 1)
        )


def certify(n: int, k: int, p: Q, a: Basis, w: Weights) -> tuple[Q, Q, Q]:
    """Return M, minimum conditional top mass and gain. Check both dual bounds."""
    assert 0 < p < 1 and 1 <= k < n
    assert len(a) == len(set(a)) == k and tuple(sorted(a)) == a
    assert 0 <= a[0] <= a[-1] < n and adjacent(a)
    assert min(w) >= 0 and moments_ok(n, k, p, a + (n,), w)
    # Upper dual: g has precisely the adjacent roots a and g(n)=1.
    # For the lower dual divide off (x-(n-1)) if present, otherwise use zero.
    cond = tuple(
        weight * (n - x) / (n * (1 - p)) for x, weight in zip(a, w[:-1], strict=True)
    )
    assert min(cond) >= 0 and moments_ok(n - 1, k - 1, p, a, cond)
    lower = cond[-1] if a[-1] == n - 1 else Q(0)
    if n <= 200:
        for j in range(n + 1):
            assert interpolate(a + (n,), j)[-1] >= (j == n)
            if j < n and a[-1] == n - 1:
                assert interpolate(a, j)[-1] <= (j == n - 1)
    if p <= Q(1, 2):
        assert lower == 0
    delta = (1 - p) * (w[-1] - p * lower)
    assert delta > 0
    return w[-1], lower, delta


def solve(n: int, k: int, p: Q) -> tuple[Basis, Weights]:
    coeff = numerators(n, k, p)
    den = p.denominator**k
    for a in bases(n, k):
        w = masses(a + (n,), coeff, den)
        if min(w) >= 0:
            return a, w
    raise AssertionError("missing basis")


def sign_changes(m: int, s: int, x: int) -> int:
    """Sturm count for the degree-s symmetric Krawtchouk polynomial."""
    u, v = 1, 2 * x - m
    sign = 1
    count = 0
    for j in range(1, s + 1):
        if sign * v < 0:
            count += 1
            sign = -sign
        u, v = v, (2 * x - m) * v - j * (m - j + 1) * u
    return count


def guess(m: int, s: int) -> Basis:
    """Candidate integer pairs near the Gaussian quadrature roots."""
    answer: list[int] = []
    for index in range(s):
        left, right = 0, m
        while right - left > 1:
            mid = (left + right) // 2
            if sign_changes(m, s, mid) > s - index - 1:
                left = mid
            else:
                right = mid
        answer.extend((left, right))
    return tuple(answer)


def sci(value: Q) -> str:
    with localcontext() as ctx:
        ctx.prec = 30
        return f"{Decimal(value.numerator) / Decimal(value.denominator):.10E}"


def main() -> None:
    for n, k, p in [
        (3, 2, Q(1, 2)),
        (8, 4, Q(1, 2)),
        (10, 4, Q(4, 5)),
        (10, 4, Q(9, 10)),
        (12, 6, Q(2, 3)),
        (16, 6, Q(3, 4)),
        (19, 8, Q(1, 2)),
    ]:
        a, w = solve(n, k, p)
        upper, lower, delta = certify(n, k, p, a, w)
        print(f"n={n} k={k} p={p} roots={a} M={upper} L={lower} gain={delta}")
    n = 1_000_001
    for k in (2, 4, 10, 20, 50, 100):
        p = Q(1, 2)
        a = guess(n - 1, k // 2)
        w = masses(a + (n,), numerators(n, k, p), 2**k)
        upper, lower, delta = certify(n, k, p, a, w)
        print(f"n={n} k={k} M={sci(upper)} L={lower} gain={sci(delta)}")
        if k == 100:
            print("Lower sites", *a[::2])
            print("Positive weights", sum(z > 0 for z in w))
            # Integer comparison to the fully independent probability.
            ratio = delta * 2**n
            digits = (
                (ratio.numerator.bit_length() - ratio.denominator.bit_length())
                * 30103
                // 100000
            )
            while ratio < 10**digits:
                digits -= 1
            while ratio >= 10 ** (digits + 1):
                digits += 1
            assert 10**digits <= ratio < 10 ** (digits + 1)
            print("floor(log10(gain / fully independent rate))", digits)


if __name__ == "__main__":
    main()
