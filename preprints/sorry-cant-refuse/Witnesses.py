"""Exact count and inspection cost for the switch relation after single tests.

Two different counts of upward-closed sets on the realized deletion poset.
The query proof uses an ordered symmetric chain decomposition of the cube.
"""

from collections import Counter
from functools import cache
from itertools import combinations, pairwise
from math import comb

from Routes import Support, witt

type Chain = tuple[int, ...]


def contained(a: int, b: int) -> bool:
    return a & b == a


def layer(r: int) -> list[int]:
    return [x for x in range(64) if x.bit_count() == r]


def by_triples() -> int:
    """Split on the twenty triple labels, then fill pairs and quads."""
    middle = layer(3)
    pairs = [
        sum(1 << j for j, t in enumerate(middle) if contained(p, t)) for p in layer(2)
    ]
    quads = [
        sum(1 << j for j, t in enumerate(middle) if contained(t, q)) for q in layer(4)
    ]
    assert {s.bit_count() for s in pairs + quads} == {4}

    # Symmetric in chosen and unchosen triples under taking complements.
    # Build popcount increments by inclusion-exclusion on the subset lattice.
    def numbers(neighbors: list[int]) -> bytearray:
        # Entry i counts the masks fully contained in i. Count supersets
        # directly. Each neighborhood has 16 freely chosen bits.
        res = bytearray(1 << len(middle))
        full = len(res) - 1
        for n in neighbors:
            free = full ^ n
            subset = free
            while True:
                res[subset | n] += 1
                if subset == 0:
                    break
                subset = (subset - 1) & free
        return res

    p = numbers(pairs)
    q = numbers(quads)
    # A selected pair and an unforced quad cannot be comparable.
    # Number of free pairs and quads for every possible middle response.
    full = len(p) - 1
    widths = [a + b for a, b in zip(p, reversed(q), strict=True)]
    assert max(widths) == 15 and widths[0] == 15
    # Two rounds. A single additional query to the top is required after
    # exactly the all-zero middle response.
    assert max(widths[0] + 1, max(widths[1:])) + 20 == 36
    # Three rounds. Reserve the final triple and first query the other
    # nineteen. Nonempty positive answers fix the top. For the all-zero
    # case ask one quad above the reserved triple instead.
    reserved = middle[-1]
    extra = next(x for x in layer(4) if contained(reserved, x))
    assert all(any(contained(x, g) for g in middle[:-1]) for x in layer(2))
    assert 19 + 1 + len(layer(4)) == 35
    assert contained(reserved, extra)
    # Bound beyond two rounds, independently check the full-cube answer
    # on every possible set of middle labels.
    assert all(a + b <= 15 for a, b in zip(p, reversed(q), strict=True))
    assert full == (1 << 20) - 1
    print("All middle responses", full + 1, "two batches", 132 * 36, "three", 132 * 35)
    # Plus one choice of the top element in the empty lower family.
    return 1 + sum(1 << (a + b) for a, b in zip(p, reversed(q), strict=True))


def antichains(elements: list[int]) -> int:
    graph = [
        sum(
            1 << j for j, y in enumerate(elements) if contained(x, y) or contained(y, x)
        )
        for x in elements
    ]

    @cache
    def count(mask: int) -> int:
        if not mask:
            return 1
        # Choose the first remaining vertex. Every antichain either omits
        # that vertex or includes it and omits all comparable vertices.
        bit = mask & -mask
        return count(mask ^ bit) + count(mask & ~graph[bit.bit_length() - 1])

    return count((1 << len(elements)) - 1)


def chain_certificate() -> list[Chain]:
    chains: list[Chain] = [(0,)]
    for i in range(6):
        new: list[Chain] = []
        b = 1 << i
        for c in chains:
            if len(c) > 1:
                new.append(tuple(x | b for x in c[:-1]))
            new.append((*c, c[-1] | b))
        chains = new
    seen: set[int] = set()
    for c in chains:
        assert c[0].bit_count() + c[-1].bit_count() == 6
        assert all(contained(x, y) and (x ^ y).bit_count() == 1 for x, y in pairwise(c))
        # Earlier value at the opposite corner forces at least one endpoint.
        for x, y, z in zip(c, c[1:], c[2:]):
            assert x ^ y ^ z in seen
        assert not seen.intersection(c)
        seen.update(c)
    assert seen == set(range(64))
    assert sum(min(2, len(c)) for c in chains) == 35
    return chains


def certificates(poset: list[int]) -> None:
    # Give the value at the full deletion to each unobserved five-set.
    # Zero and one deletions are already known to preserve the verdict.
    def extend(mask: int) -> int:
        if mask.bit_count() < 2:
            return -1
        if mask.bit_count() == 5:
            return 63
        assert mask in poset
        return mask

    def monotone(w: set[int]) -> bool:
        v = [extend(x) in w for x in range(64)]
        return all(not v[x] or v[x | (1 << j)] for x in range(64) for j in range(6))

    def path(w: set[int], chains: list[Chain]) -> list[int]:
        seen: dict[int, bool] = {-1: False}
        path: list[int] = []
        for chain in chains:
            num = 0
            for i in chain:
                x = extend(i)
                if x in seen:
                    continue
                if any(y >= 0 and contained(y, x) and z for y, z in seen.items()):
                    seen[x] = True
                elif any(y >= 0 and contained(x, y) and not z for y, z in seen.items()):
                    seen[x] = False
                else:
                    path.append(x)
                    seen[x] = x in w
                    num += 1
                assert seen[x] == (x in w)
            assert num <= 2
        assert set(poset) <= set(seen)
        return path

    chains = chain_certificate()
    base = {x for x in poset if x.bit_count() >= 3}
    asked = path(base, chains)
    assert set(asked) == set(layer(2) + layer(3))
    for x in layer(2) + layer(3):
        # All these alternatives give the same answers except at x.
        assert monotone(base ^ {x})
    for x in poset:
        conn = {y for y in poset if contained(x, y)}
        assert monotone(conn) and monotone(conn - {x})
        for witness in (conn, conn - {x}):
            assert len(path(witness, chains)) <= 35
    assert path(set(), chains).count(63) == 1
    print("Chains by length", sorted(Counter(map(len, chains)).items()))
    print("Full switch relation. Adaptive", 132 * len(asked), "fixed", 132 * len(poset))


def pivotal(sets: list[Support], complements: dict[Support, Support]) -> None:
    """One batch to decide whether every source has an outgoing witness."""
    all_sources = set(sets)
    count = 0
    for target in sets:
        missing = {s: target - s for s in sets if s != target}
        for d in set(missing.values()):
            source = next(s for s, difference in missing.items() if difference == d)
            # Other targets accept only full deletions as witnesses, except
            # the source's complement, which has no witnesses into it.
            other = {
                complements[t] for t in sets if t not in (target, complements[source])
            }
            # At this target toggle exactly the coordinate d in its upward set.
            with_d = {s for s, difference in missing.items() if d <= difference}
            without_d = {s for s, difference in missing.items() if d < difference}
            assert other | with_d == all_sources
            assert other | without_d == all_sources - {source}
            count += 1
    assert count == 6732
    print("Every choice a cause, one batch. Pivotal labels", count)


def main() -> None:
    sets = witt()
    all_points = frozenset(range(12))
    complements = {s: all_points - s for s in sets}
    assert set(complements.values()) == set(sets)
    sizes = {2: 3, 3: 2, 4: 3, 6: 1}
    poset = [x for r in sizes for x in layer(r)]
    for t in sets:
        diff = Counter(t - s for s in sets if t != s)
        assert all(
            diff[frozenset(x)] == z
            for r, z in sizes.items()
            for x in combinations(t, r)
        )
        assert len(diff) == len(poset) == 51
        assert (
            sum(diff.values()) == sum(comb(6, r) * z for r, z in sizes.items()) == 131
        )
        assert [s for s in sets if not s & t] == [complements[t]]
    u = by_triples()
    assert antichains([63] + layer(2) + layer(4) + layer(3)) == u
    print("Patterns per target", u)
    print("Digits of full count", len(str(u**132)))
    print("Bits needed for full count", (u**132 - 1).bit_length())
    print("Possible sets of actual causes", 2**132)
    certificates(poset)
    print("One specified cause", 131, "any cause", 132)
    pivotal(sets, complements)


if __name__ == "__main__":
    main()
