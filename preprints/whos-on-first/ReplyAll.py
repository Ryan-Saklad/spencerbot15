"""Exact checks for the correspondence problem. Python 3.13, standard library."""

from fractions import Fraction
from itertools import combinations, product
from math import comb

type Pair = tuple[int, int]
type Block = tuple[int, ...]
type Plan = list[Block]


def plane(p: int) -> Plan:
    """Affine lines, one point per direction, and the line at infinity (p prime)."""
    assert p >= 2 and all(p % j for j in range(2, p))
    lines: Plan = []
    for a, b in product(range(p), repeat=2):
        lines.append(tuple(p * x + (a * x + b) % p for x in range(p)) + (p * p + a,))
    for x in range(p):
        lines.append(tuple(range(p * x, p * x + p)) + (p * p + p,))
    lines.append(tuple(range(p * p, p * p + p + 1)))
    return lines


def verify_plane(lines: Plan) -> None:
    v = len(lines)
    k = len(lines[0])
    assert v == k * (k - 1) + 1
    owners: dict[Pair, int] = {}
    for i, line in enumerate(lines):
        assert len(set(line)) == len(line) == k
        for e in combinations(sorted(line), 2):
            assert e not in owners
            owners[e] = i
    assert set(owners) == set(combinations(range(v), 2))
    for r in (1, 2, 7, 1000):
        for p in (Fraction(1, 2), Fraction(3, 5), Fraction(1)):
            means = {
                p * r * (i + 1) + (1 - p) * r * (v - i) for i in set(owners.values())
            }
            assert max(means) == r * (1 + (v - 1) * p)
            assert (len(means) == 1) == (p == Fraction(1, 2))


def check(m: int, k: int, r: int, deficit: int, letters: Plan) -> int:
    """Scan events directly. m names, v nominal slots, packing size v-deficit."""
    b, n = comb(k, 2), comb(m, 2)
    v, rem = divmod(n, b)
    assert rem == 0
    marks: dict[Pair, list[int]] = {pair: [] for pair in combinations(range(m), 2)}
    seen: list[set[Pair]] = [set() for _ in range(r)]
    for index, line in enumerate(letters, 1):
        assert len(set(line)) == len(line) <= k
        for pair in combinations(sorted(line), 2):
            if index <= r * v:
                seen[index % r].add(pair)
            if len(marks[pair]) < r:
                marks[pair].append(index)
    assert all(len(row) == r for row in marks.values())
    wait = sum(row[-1] for row in marks.values())
    times = [t for row in marks.values() for t in row]
    s = sum(times) - b * sum(range(1, r * v + 1))
    g = r * wait - sum(times) - n * comb(r, 2)
    c = sum(t > r * v for t in times)
    holes = [sum(t <= row[-1] - r for t in row) for row in marks.values()]
    assert b * s >= c * c and g >= sum(h * h for h in holes)
    assert all(n - len(part) >= deficit for part in seen)
    assert r * deficit <= sum(n - len(part) for part in seen) <= c + sum(holes)
    assert 2 * (s + g) == r * (2 * wait - r * n * (v + 1))
    assert (n + b) * (s + g) >= (r * deficit) ** 2
    if r == 1:
        assert 2 * (s + g) >= deficit * (deficit + 1)
    blocks = [letters[i] for i in range(0, v * r, r)]
    packed = all(letters[i] == blocks[i // r] for i in range(v * r))
    perfect = len({e for line in blocks for e in combinations(sorted(line), 2)}) == n
    assert (s + g == 0) == (perfect and packed)
    return wait


def exhaustive() -> None:
    """The four triples on four names all intersect in a pair. D=1, v=2."""
    lines = list(combinations(range(4), 3))
    assert all(len(set(a) & set(b)) == 2 for a, b in combinations(lines, 2))
    for r in (1, 2):
        # Every irredundant schedule can be padded to exactly r copies of each list.
        waits = [
            check(4, 3, r, 1, list(order))
            for order in product(lines, repeat=4 * r)
            if all(order.count(line) == r for line in lines)
        ]
        assert min(waits) == 10 * r
        print(f"Four names, r={r}, schedules={len(waits)}, min sum={min(waits)}")


def dispatch() -> None:
    """Explicit construction for 157 names. List order is part of the certificate."""
    affine = [line[:-1] for line in plane(11)[:-1]]
    a, b, c = (tuple(range(i, i + 12)) for i in (121, 133, 145))
    base = [
        affine[11 * slope + index] + (a[slope], b[slope])
        for index in range(11)
        for slope in range(12)
    ]
    plan = base[:12] + [a + (c[0],), b + (c[0],), c + (0,)] + base[12:]
    halves = [a[:6], a[6:], b[:6], b[6:]]
    for i, j in ((0, 1), (1, 0), (0, 0), (1, 1)):
        plan.append(halves[i] + halves[2 + j] + (c[1 + 2 * i + j],))
    for start in range(1, 120, 7):
        for part in (c[:6], c[6:]):
            plan.append(part + tuple(range(start, start + 7)))
    for part in (c[6:], c[:6]):
        plan.extend(part + side + (120,) for side in halves)

    hits: dict[Pair, int] = {}
    gains: list[int] = []
    for i, line in enumerate(plan, 1):
        assert len(line) == len(set(line)) == 13
        before = len(hits)
        for e in combinations(sorted(line), 2):
            hits.setdefault(e, i)
        gains.append(len(hits) - before)
    assert set(hits) == set(combinations(range(157), 2))
    assert gains == (
        [78] * 15 + [77] * 120 + [48] * 2 + [42] * 37 + [36] * 3 + [24] + [18] * 3
    )
    total = sum(hits.values())
    assert total == 995508 and total * 10 < 813 * len(hits)
    assert check(157, 13, 1, 0, plan) == total
    # Up to sign, the multipliers 1..78 permute all possible differences.
    for d in range(1, 157):
        assert {min(a * d % 157, -a * d % 157) for a in range(1, 79)} == set(
            range(1, 79)
        )
    assert {(x, (x + b0) % 157) for x in range(157) for b0 in range(157)} == set(
        product(range(157), repeat=2)
    )
    print(f"157 names, {len(plan)} messages, mean {total}/{len(hits)} < 81.3")


type Triple = tuple[int, int, int]
type Plane = tuple[Triple, ...]


def receipts() -> None:
    """Independent exact cover enumeration of STS(7), in lexicographic order."""
    vertices = range(1, 8)
    pairs = list(combinations(vertices, 2))
    lines = list(combinations(vertices, 3))
    edges = {t: set(combinations(t, 2)) for t in lines}
    covers: list[Plane] = []

    def visit(remaining: set[Pair], chosen: Plane) -> None:
        if not remaining:
            covers.append(tuple(sorted(chosen)))
            return
        first = min(remaining)
        for t in lines:
            if first in edges[t] and edges[t] <= remaining:
                visit(remaining - edges[t], (*chosen, t))

    visit(set(pairs), ())
    covers.sort()
    assert len(set(covers)) == len(covers) == 30
    assert set(covers[0]).isdisjoint(covers[9])
    assert all(len(set(a + b + c)) < 21 for a, b, c in combinations(covers, 3))
    twice = [0, 0, 9, 10, 14, 17, 18, 21, 25, 26]
    thrice = [0, 0, 1, 8, 9, 10, 14, 17, 17, 19, 20, 21, 24, 25, 26]
    for count, certificate in ((2, twice), (3, thrice)):
        assert all(sum(t in covers[i] for i in certificate) == count for t in lines)

    def words(indices: list[int]) -> dict[Pair, Plane]:
        return {
            p: tuple(next(t for t in covers[i] if p in edges[t]) for i in indices)
            for p in pairs
        }

    def distance(x: Plane, y: Plane) -> int:
        return sum(a != b for a, b in zip(x, y, strict=True))

    record = words([10, 0, 9, 14, 21])
    assert covers[10] == (
        (1, 2, 4),
        (1, 3, 7),
        (1, 5, 6),
        (2, 3, 5),
        (2, 6, 7),
        (3, 4, 6),
        (4, 5, 7),
    )
    assert min(distance(a, b) for a, b in combinations(record.values(), 2)) == 3
    decoded: dict[Plane, Pair] = {}
    for p, answer in record.items():
        for j in range(5):
            for t in lines:
                observed = (*answer[:j], t, *answer[j + 1 :])
                assert decoded.setdefault(observed, p) == p
    assert len(decoded) == 21 * (1 + 5 * 34)
    example = ((2, 3, 5), (2, 5, 7), (1, 3, 6), (1, 2, 5), (2, 4, 5))
    assert example[2] in covers[9]
    assert decoded[example] == (2, 5) and record[2, 5][2] == (2, 5, 6)
    print("30 planes, 4060 triples of planes, multiplicity 2 and 3 certificates")
    print(f"Five rounds, {len(decoded)} decodable records, receipt 3 corrected to 256")


def main() -> None:
    fano = [
        tuple(int(x) - 1 for x in s)
        for s in ["124", "235", "346", "457", "156", "267", "137"]
    ]
    verify_plane(fano)
    for r in (1, 2, 7):
        plan = [line for line in fano for _ in range(r)]
        assert check(7, 3, r, 0, plan) == check(7, 3, r, 0, plan[::-1]) == 84 * r
        for i, j in combinations(range(len(plan)), 2):
            edit = plan.copy()
            edit[i], edit[j] = edit[j], edit[i]
            assert (check(7, 3, r, 0, edit) == 84 * r) == (r == 1 or edit == plan)
    print("Fano schedule, reversal and all single swaps for r=1,2,7 passed")
    for p in (2, 3, 5, 7, 11, 13):
        lines = plane(p)
        verify_plane(lines)
        print(f"Order {p}, {len(lines)} names, equal mean/r={(len(lines) + 1) // 2}")
    exhaustive()
    dispatch()
    receipts()
    q = 12
    v = q * q + q + 1
    n = comb(v, 2)
    # Conditional arithmetic only. Stinson's bound assumes nonexistence.
    deficit = v - ((2 * q * q + q - 1) // 2)
    gap = Fraction(comb(deficit + 1, 2), n)
    assert (v, n, deficit) == (157, 12246, 8)
    assert gap > Fraction(29, 10000) > Fraction(2, 1000)
    print(f"Order 12 if no plane, single-delivery lower bound 79 + {gap}")


if __name__ == "__main__":
    main()
