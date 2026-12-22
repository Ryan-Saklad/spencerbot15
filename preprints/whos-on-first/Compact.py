"""Exact finite checks for the compact all-orders construction, Python 3.13.

Construct the outstanding terms and their orientations. Check the arithmetic
reserve by counting candidates and testing local transfers and congruences.
The reserve is not materialized. The universal claims and joint existence of
permanent repairs rely on the written proof.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import pairwise
from math import comb, factorial, gcd, lcm

type Term = tuple[frozenset[int], int]
type Layer = list[list[Term]]

B = 10
K = 1 << B
M = K // 2
A = K // 4
L = lcm(*range(1, K))
SIZES = range(2 * B, 3 * B)
PEOPLE = range(K)
CORE = frozenset(range(11))
PRIVATE = [frozenset(range(11 + 8 * j, 19 + 8 * j)) for j in range(B)]
FILL = 11 + 8 * B
N = comb(K - 2, M - 1)


def weight(size: int) -> int:
    return (K - 1) * comb(K - 2, size - 1)


def layer(j: int) -> Layer:
    """Indices start at zero. Author K-1 is the designated transfer partner."""
    r = SIZES[j]
    pool = frozenset(range(FILL, FILL + r - 1 - 19))
    committee = CORE | PRIVATE[j] | pool
    assert len(committee) == r - 1
    cyclic = sorted(committee)
    x, y, z, w = [i for i in PEOPLE if i not in committee][:4]
    triples = {
        i: (cyclic[(t + 1) % len(cyclic)], cyclic[(t + 2) % len(cyclic)])
        for t, i in enumerate(cyclic)
    }

    rows: Layer = []
    small: set[frozenset[int]] = set()
    for i in PEOPLE:
        terms: list[Term]
        if i in committee:
            u, v = triples[i]
            assert len({i, u, v}) == 3
            terms = [
                ((committee - {u}) | {x, y}, 1),
                ((committee - {v}) | {z, w}, 1),
                ((committee - {i, u, v}) | {x, y, z, w}, -1),
            ]
        else:
            terms = [(committee | {i}, 1)]
        actual: Counter[int] = Counter()
        for group, sign in terms:
            assert len(group) == r and group not in small
            small.add(group)
            assert len(group & CORE) >= 8 and len(group & PRIVATE[j]) >= 5
            assert all(len(group & p) <= 4 for p in PRIVATE if p != PRIVATE[j])
            for name in group:
                actual[name] += sign
        target = Counter(committee)
        target[i] += 1
        assert actual == target and sum(sign for _, sign in terms) == 1
        # Store the orientation that will be turned on if this bit changes.
        direction = 1 - 2 * ((i >> j) & 1)
        rows.append([(group, direction * sign) for group, sign in terms])
    assert len(small) == K + 2 * (r - 1)
    return rows


def scaled_scores() -> list[int]:
    """Signed deviations from uniform in units of 1/(2L)."""
    assert lcm(L, K) == 2 * L and 2 * L % K == 0
    assert all(L % weight(r) == 0 and weight(r) == weight(K - r) for r in SIZES)
    coeff = [L // weight(r) for r in SIZES]
    assert all(c > 2 * d for c, d in pairwise(coeff))
    scores = [
        sum((2 * ((i >> j) & 1) - 1) * c for j, c in enumerate(coeff)) for i in PEOPLE
    ]
    assert sum(scores) == 0 and len(set(scores)) == K
    assert len({v % 2 for v in scores}) == 1
    assert min(scores) + 2 * L // K > 0
    descending = sorted(PEOPLE, key=lambda i: scores[i], reverse=True)
    assert descending == sorted(PEOPLE, key=lambda i: f"{i:010b}"[::-1], reverse=True)
    return scores


def check_changes(layers: list[Layer], scores: list[int], order: list[int]) -> int:
    """Sum the activated incidence vectors and center their actual sizes."""
    assert sorted(order) == list(PEOPLE)
    out = scores.copy()
    used = 0
    for j, rows in enumerate(layers):
        count = [0] * K
        uniform = size_sum = 0
        for i in PEOPLE:
            if ((i ^ order[i]) >> j) & 1:
                for group, sign in rows[i]:
                    # A complement gives one to everyone except the small set.
                    uniform += int(sign < 0)
                    size_sum += len(group) if sign > 0 else K - len(group)
                    for name in group:
                        count[name] += sign
                    used += 1
        for i in PEOPLE:
            centered = K * (count[i] + uniform) - size_sum
            difference = ((order[i] >> j) & 1) - ((i >> j) & 1)
            assert centered == K * difference
            out[i] += 2 * (L // weight(SIZES[j])) * centered // K
    assert out == [scores[i] for i in order]
    return used


def test_incidence() -> None:
    assert FILL + 3 * B < K and max(SIZES) < A
    assert 1 + (factorial(K) - 1).bit_length() == 8771
    layers = [layer(j) for j in range(B)]
    terms = [term for rows in layers for row in rows for term in row]
    assert len({group for group, _ in terms}) == len(terms)
    assert len(terms) == K * B + 5 * B**2 - 3 * B == 10710
    special = sum(len(row) == 3 for rows in layers for row in rows)
    assert special == sum(r - 1 for r in SIZES) == 235
    scores = scaled_scores()
    assert check_changes(layers, scores, [K - i - 1 for i in PEOPLE]) == len(terms)
    assert check_changes(layers, scores, list(PEOPLE)) == 0
    for order in ([i ^ (i >> 1) for i in PEOPLE], [(423 * i + 5) % K for i in PEOPLE]):
        check_changes(layers, scores, order)
    print(
        f"{K * B} signed identities, {special} exceptional triples, {len(terms)} distinct terms."
    )
    print(
        "All target scores distinct. Four assignment checks, including every bit reversed."
    )


def discrepancy_bound() -> Q:
    """Bound on half the sum of absolute residuals after all reserve steps."""
    return (
        4 * (6 * B + 2) * Q(1, 2 ** (2 * B))
        + Q(2 * K**3, 2**A)
        + Q(K * B, 4 * weight(2 * B))
        + Q(K, 4 * weight(M))
        + Q(K**3, weight(A))
    )


def test_bounds() -> None:
    """Finite instances of the growth comparisons and the middle-layer bounds."""
    for a in range(256, 1025):
        # Ratio of (27/4)^(a-12)/(3a-35) versus 2(4a)^3 2^(2a).
        assert 27 * (3 * a - 35) * a**3 > 16 * (3 * a - 32) * (a + 1) ** 3
    x = A - 12
    supply = comb(K - 22, x)
    assert supply >= comb(3 * x, x)
    assert comb(3 * x, x) * 4**x * (3 * x + 1) >= 27**x
    assert 27**x > 4**x * (3 * x + 1) * 2 * K**3 * 2**M
    assert 2 * K * (K - 1) * (M - A) < K**3
    lower = comb(K - 13, A - 7)
    assert lower >= supply
    assert all(comb(K - 13, t - 7) >= lower for t in range(A, M))

    h = SIZES.start
    tail = 4 * (6 * B + 2) * Q(1, 2**h)
    eta = tail + Q(2 * K**3, 2**A)
    assert tail == 2 * sum((Q(3 * r - 1, 2**r) for r in SIZES), Q()) + Q(
        4 * (3 * SIZES.stop + 2), 2**SIZES.stop
    )
    assert 24 * (B + 1) + 8 < 2 * (24 * B + 8) and 16 < 2**A
    assert K * tail == Q(24 * B + 8, K) == Q(62, 256)
    assert K * (eta - tail) == Q(2 * K**4, 2**A) < Q(1, 512)
    middle = comb(K, M)
    for r in (*SIZES, h - 1, A):
        assert comb(K - r, M - r) * 2**r <= middle
    floor = (K - 1) * comb(K - 2, 6)
    assert weight(M) >= weight(A) >= weight(h) >= floor
    bound = discrepancy_bound()
    assert K * (bound - eta) <= Q(2 * K**4, floor) <= Q(184320, K**3) < Q(1, 512)
    assert K * bound < Q(63, 256)
    assert weight(M) == (K - 1) * N and K - 2 <= N and middle < 4 * N
    deletions = 1 + 2 * bound * weight(M)
    excluded = 2 * (4 * eta * N + deletions)
    assert excluded <= 2 + 4 * (K + 1) * bound * N < N
    assert Q(2, K - 2) + Q(63 * (K + 1), 64 * K) < 1
    print("Reserve supply and shadow bounds checked at k=1024.")
    print("Total residual bound kE < 63/256 and strict middle-layer capacity checked.")
    print("Binomial lower-bound growth ratio checked at a=256 through 1024.")


def test_reserve() -> None:
    """Check the suffix LCM ladder and sample exchanges at every reserve size."""
    suffix = weight(M)
    assert L % suffix == 0 and (L // suffix) % 2 == 1
    residues = 0
    for t in range(M - 1, A - 1, -1):
        now = lcm(weight(t), suffix)
        d = now // suffix
        step = now // weight(t)
        assert gcd(step, d) == 1 and d <= t < K
        assert t * weight(t + 1) == (K - 1 - t) * weight(t)
        assert {j * step % d for j in range(d)} == set(range(d))
        residues += d
        suffix = now
    assert suffix == L

    roster = frozenset(PEOPLE)
    pivot = K - 1
    for t in range(A, M):
        for i in (0, 20):
            core = frozenset(sorted(CORE - {i})[:6])
            outside = sorted(roster - CORE - {pivot, i})
            s = core | {pivot} | frozenset(outside[: t - 7])
            other = (s - {pivot}) | {i}
            assert len(s) == len(other) == t
            assert len(s & CORE) == 6 and len(other & CORE) in (6, 7)
            # Adding other and the complement of s gives this transfer.
            assert other != roster - s
            incidence = Counter(other) + Counter(roster - s)
            assert all(incidence[v] == 1 + (v == i) - (v == pivot) for v in PEOPLE)
    # Sample direct deletions between arbitrary authors, in both directions.
    for donor, recipient in ((1, 2), (2, 1), (0, 18), (22, 3), (40, 55)):
        s = frozenset(sorted(roster - {donor, recipient})[: M - 1]) | {donor}
        other = (s - {donor}) | {recipient}
        assert len(s) == len(other) == M and s != roster - other
        deleted = Counter(s) + Counter(roster - other)
        assert all(deleted[v] == 1 - (v == recipient) + (v == donor) for v in PEOPLE)
    print(f"{M - A} suffix LCM steps, {residues} residue classes.")
    print(
        "Local transfer identities checked at every size for core and noncore recipients."
    )


def test_repair() -> None:
    """Exercise the arithmetic algorithm on two explicit reference grids.

    These are threshold scores before and after deleting one middle win.
    They are examples for the conversion, not scores of the reserved game.
    """
    target = scaled_scores()
    half = L // weight(M)
    ladder: list[tuple[int, int, int, int]] = []
    suffix = weight(M)
    for t in range(M - 1, A - 1, -1):
        denom = weight(t)
        current = lcm(denom, suffix)
        d, step = current // suffix, current // denom
        ladder.append((d, step, pow(step, -1, d), L // denom))
        suffix = current
    ladder.reverse()
    for deleted in (0, 1):
        # Delete the even-index middle set in the second reference grid.
        # If parity demands a correction, delete its complement.
        start = [deleted * half * (2 * (i % 2) - 1) for i in PEOPLE]
        missing = [goal - old for goal, old in zip(target, start, strict=True)]
        parity = missing[0] % 2
        assert parity == deleted and all(x % 2 == parity for x in missing)
        remaining = [
            x + parity * half * (2 * (i % 2) - 1) for i, x in enumerate(missing)
        ]
        assert all(x % 2 == 0 for x in remaining)
        balance = [x // 2 for x in remaining]
        for i in range(K - 1):
            value = balance[i]
            payment = 0
            for d, step, inverse, units in ladder:
                h = value * inverse % d
                assert 0 <= h < d <= K
                value, remainder = divmod(value - h * step, d)
                assert remainder == 0
                payment += h * units
            assert balance[i] - payment == value * half
            balance[i] -= payment
            balance[-1] += payment

        # Settle the remaining credits directly. A positive value is a deficit.
        assert sum(balance) == 0 and all(v % half == 0 for v in balance)
        units_left = [v // half for v in balance]
        surplus = [i for i in PEOPLE if units_left[i] < 0]
        deficit = [i for i in PEOPLE if units_left[i] > 0]
        mass = sum(units_left[i] for i in deficit)
        assert 2 * mass == sum(abs(v) for v in units_left)
        assert mass <= discrepancy_bound() * weight(M)
        paid = 0
        while deficit:
            donor, recipient = surplus[-1], deficit[-1]
            quantity = min(-units_left[donor], units_left[recipient])
            assert quantity > 0
            units_left[donor] += quantity
            units_left[recipient] -= quantity
            paid += quantity
            if not units_left[donor]:
                surplus.pop()
            if not units_left[recipient]:
                deficit.pop()
        assert not surplus and not any(units_left)
        assert (
            paid == mass
            and parity + 2 * paid <= 1 + 2 * discrepancy_bound() * weight(M)
        )
    print("Two reference grids repaired arithmetically, including both parities.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are enabled.")
    test_incidence()
    test_bounds()
    test_reserve()
    test_repair()
