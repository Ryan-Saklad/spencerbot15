"""Enumerate monotone games and verify the order witnesses. Python 3.13, standard library.

A coalition S uses bit i-1 for author i. A game uses bit S for the value at S.
A third, temporary kind of bit set indexes *games* in a list of candidate games.
Every score is an integer count of pivotal permutations, with denominator n!.

Run with assertions enabled. No files, random seeds or precomputed tables are used.
"""

from collections import Counter
from collections.abc import Iterator
from functools import cache
from itertools import pairwise, permutations
from math import factorial, prod

type Scores = tuple[int, ...]
type Relabeling = tuple[int, ...]


def bits(mask: int) -> Iterator[int]:
    """Indices of the set bits, in increasing order."""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def wins(game: int, s: int) -> bool:
    return bool(game & (1 << s))


def minimal(game: int) -> tuple[int, ...]:
    return tuple(s for s in bits(game) if all(not wins(game, s ^ (1 << i)) for i in bits(s)))


def closure(n: int, generators: tuple[int, ...]) -> int:
    return sum(1 << s for s in range(1 << n) if any(g & s == g for g in generators))


def from_text(n: int, text: str) -> int:
    generators = tuple(sum(1 << (int(i) - 1) for i in tag) for tag in text.split())
    game = closure(n, generators)
    assert sorted(generators) == list(minimal(game))
    return game


def describe(game: int) -> str:
    return " ".join("".join(str(i + 1) for i in bits(s)) for s in minimal(game))


def pivotal(n: int, game: int) -> Scores:
    """Direct losing-to-winning swings, weighted by permutations on either side."""
    weight = [factorial(k) * factorial(n - 1 - k) for k in range(n)]
    return tuple(
        sum(weight[s.bit_count()] for s in range(1 << n)
            if not s & (1 << i) and not wins(game, s) and wins(game, s | (1 << i)))
        for i in range(n)
    )


def direct_permutations(n: int, game: int) -> Scores:
    """Separate check of selected examples, by literal arrival order."""
    counts = [0] * n
    assert not wins(game, 0)
    for order in permutations(range(n)):
        s = 0
        for i in order:
            s |= 1 << i
            if wins(game, s):
                counts[i] += 1
                break
        else:
            raise AssertionError("grand coalition lost")
    return tuple(counts)


@cache
def slices(n: int) -> tuple[int, ...]:
    """All monotone tables, including constant tables, up through five players."""
    if n == 0:
        return 0, 1
    smaller = slices(n - 1)
    return tuple(
        lo | (hi << (1 << (n - 1)))
        for lo in smaller for hi in smaller if lo & hi == lo
    )


def incidence(n: int, games: tuple[int, ...]) -> list[int]:
    """Column s indexes every game admitting coalition s."""
    columns = [0] * (1 << n)
    for j, game in enumerate(games):
        bit = 1 << j
        for s in bits(game):
            columns[s] |= bit
    return columns


def signed_contributions(n: int) -> list[Scores]:
    """Linearize each pivotal sum as the upper endpoint minus the lower endpoint.

    A winning coalition S contributes (|S|-1)! (n-|S|)! to each member,
    and -|S|! (n-|S|-1)! to each outsider. No term calls factorial(-1).
    """
    fact = [factorial(i) for i in range(n + 1)]
    out = []
    for s in range(1 << n):
        k = s.bit_count()
        out.append(tuple(
            fact[k - 1] * fact[n - k] if s & (1 << i) else -fact[k] * fact[n - k - 1]
            for i in range(n)
        ))
    return out


def slice_score(rows: list[Scores], game: int, offset: int, n: int) -> Scores:
    """Contributions to the n-player scores from one (n-1)-player slice."""
    total = [0] * n
    for s in bits(game):
        for i, v in enumerate(rows[offset + s]):
            total[i] += v
    return tuple(total)


def weak_order_columns(lo: list[Scores], hi: list[Scores], n: int) -> list[dict[int, int]]:
    """For each adjacent pair, cache the upper slices that restore nondecreasing order."""
    columns = []
    for i in range(n - 1):
        # Required upper increment = negative of lower increment.
        thresholds = sorted({s[i] - s[i + 1] for s in lo}, reverse=True)
        gains = sorted((s[i + 1] - s[i], j) for j, s in enumerate(hi))
        valid = 0
        lookup = {}
        for need in thresholds:
            while gains and gains[-1][0] >= need:
                _, j = gains.pop()
                valid |= 1 << j
            lookup[need] = valid
        columns.append(lookup)
    return columns


def canonical(n: int) -> tuple[int, int, dict[int, Scores]]:
    """Count every table, then retain one representative per strictly ranked orbit.

    Enumerate (lo,hi) satisfying lo <= hi by intersecting incidence columns
    for the minimal winners of lo. All those pairs count toward the total.
    Restrict to weakly sorted vectors before visiting pairs individually.
    A tied vector of multiplicities m_i can be ordered n! / product(m_i!) ways.
    Summing this weight over every weakly sorted table recovers the total,
    without needing to assume tied tables have trivial automorphism groups.
    """
    half = slices(n - 1)
    step = 1 << (n - 1)
    columns = incidence(n - 1, half)
    rows = signed_contributions(n)
    lower = [slice_score(rows, g, 0, n) for g in half]
    upper = [slice_score(rows, g, step, n) for g in half]
    order = weak_order_columns(lower, upper, n)
    all_upper = (1 << len(half)) - 1
    total = recovered = 0
    normalized_spectra: set[Scores] = set()
    strict: dict[int, Scores] = {}
    for lo, left in zip(half, lower, strict=True):
        choices = all_upper
        for s in minimal(lo):
            choices &= columns[s]
        total += choices.bit_count()
        for i, column in enumerate(order):
            choices &= column[left[i] - left[i + 1]]
        for index in bits(choices):
            hi = half[index]
            assert lo & hi == lo
            g = lo | (hi << step)
            v = tuple(a + b for a, b in zip(left, upper[index], strict=True))
            assert all(a <= b for a, b in pairwise(v))
            recovered += factorial(n) // prod(factorial(m) for m in Counter(v).values())
            if g in (0, (1 << (1 << n)) - 1):
                assert not any(v)
                continue
            assert sum(v) == factorial(n) and min(v) >= 0
            normalized_spectra.add(v)
            if len(set(v)) == n:
                assert pivotal(n, g) == v
                strict[g] = v
    assert recovered == total
    if n <= 5:
        # Brute force by the original swing formula without the ordering filter.
        simple = {g: pivotal(n, g) for g in slices(n)}
        assert len(simple) == total
        assert {g: v for g, v in simple.items() if all(a < b for a, b in pairwise(v))} == strict
        assert {tuple(sorted(v)) for v in simple.values() if any(v)} == normalized_spectra
    return total, len(normalized_spectra), strict


def relabelings(n: int) -> list[Relabeling]:
    """A permutation maps original players to ranks, then coalitions to rank sets."""
    return [
        tuple(sum(1 << rank[i] for i in bits(s)) for s in range(1 << n))
        for rank in permutations(range(n))
    ]


def order_counts(n: int, strict: dict[int, Scores]) -> dict[int, tuple[int, int]]:
    """For each strict base, count attainable strict orders, free and fixed spectrum.

    An order works iff some canonical target wins every rank image of a
    minimal winning coalition of the base. A strict order determines the
    rank map uniquely. Reuse a target across orders by relabeling.
    """
    images = relabelings(n)
    columns = incidence(n, tuple(strict))
    groups: dict[Scores, int] = {}
    for j, v in enumerate(strict.values()):
        groups[v] = groups.get(v, 0) | (1 << j)
    every = (1 << len(strict)) - 1
    result = {}
    for base, v in strict.items():
        free = fixed = 0
        generators = sorted(minimal(base), key=int.bit_count)
        for rank in images:
            allowed = every
            for s in generators:
                allowed &= columns[rank[s]]
                if not allowed:
                    break
            free += bool(allowed)
            fixed += bool(allowed & groups[v])
        assert 1 <= fixed <= free <= factorial(n)
        result[base] = free, fixed
    return result


def six_examples(strict: dict[int, Scores], counts: dict[int, tuple[int, int]]) -> None:
    base = from_text(6, "2346 1356 2356 456")
    x = from_text(6, "123 124 45 36 246 56")
    y = from_text(6, "34 25 135 16 236 46 56")
    fixed = from_text(6, "1234 1345 2345 1246 1346 2346 256 356 1456")
    print("\nSix authors. Masks, pivotal counts and minimal winners.")
    for g in (base, x, y, fixed):
        assert direct_permutations(6, g) == strict[g]
        print(f"  {g:#018x} {strict[g]}  {describe(g)}")
    assert all(wins(x & y, s) for s in range(64) if s.bit_count() >= 4)
    assert all(wins(x | y, s) for s in range(64) if s.bit_count() == 3)
    assert counts[base][0] == max(pair[0] for pair in counts.values()) == 720
    assert counts[fixed][1] == max(pair[1] for pair in counts.values()) == 688
    targets = [g for g in strict if strict[g] == strict[fixed]]
    fixed_orders: set[tuple[int, ...]] = set()
    for rank in relabelings(6):
        # Cross-check full winning tables rather than just the generators.
        moved = sum(1 << rank[s] for s in bits(base))
        assert moved & x == moved or moved & y == moved
        moved = sum(1 << rank[s] for s in bits(fixed))
        if any(moved & g == moved for g in targets):
            # Singleton images are one-hot ranks in increasing credit order.
            order = tuple(sorted(range(6), key=lambda i: rank[1 << i], reverse=True))
            fixed_orders.add(order)
    fixed_count = len(fixed_orders)
    assert fixed_count == 688
    # Every five-name relative order must survive each possible deletion.
    for omitted in range(6):
        projected = {tuple(i for i in order if i != omitted) for order in fixed_orders}
        assert len(projected) == factorial(5)
    free_optima = sum(free == 720 for free, _ in counts.values())
    fixed_optima = sum(same == 688 for _, same in counts.values())
    print(f"  Canonical bases attaining the maxima: free {free_optima}, fixed {fixed_optima}.")
    print(f"  Fixed-spectrum witness: {len(targets)} canonical targets, {fixed_count} orders.")
    print("  Target masks for that spectrum:")
    for target in sorted(targets):
        print(f"    {target:#018x}")


def seven_example() -> None:
    triples = "236 256 356 126 123 567 156 267 125 136 245"
    upper = from_text(7, triples) | sum(1 << s for s in range(128) if s.bit_count() >= 4)
    dual = sum(1 << s for s in range(128) if not wins(upper, 127 ^ s))
    v = pivotal(7, upper)
    assert len(set(v)) == 7 and pivotal(7, dual) == v
    assert direct_permutations(7, upper) == direct_permutations(7, dual) == v
    assert all(s.bit_count() >= 4 for s in bits(dual))
    assert closure(7, minimal(dual)) == dual
    seen: set[Scores] = set()
    for perm in permutations(range(7)):
        moved = sum(1 << sum(1 << perm[i] for i in bits(s)) for s in bits(upper))
        assert dual & moved == dual
        scores = pivotal(7, moved)
        assert all(scores[perm[i]] == v[i] for i in range(7))
        seen.add(scores)
    assert len(seen) == factorial(7)
    print("\nSeven authors. Direct witness only, no seven-player enumeration.")
    print(f"  Base {dual:#034x}, target {upper:#034x}")
    print(f"  Common pivotal counts {v}. Fixed-spectrum orders: {len(seen)}.")


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("All includes the two constant tables. Normalized excludes both.")
    print("Spectra are sorted vectors for normalized games. Canonical means strictly increasing.")
    print("Maxima range over strict bases. A dash means there are no such bases.")
    print("n      All  Normalized  Spectra  Strict labeled  Canonical  Strict spectra  Free  Fixed")
    witness = from_text(5, "234 135 235 45")
    for n in range(2, 7):
        total, spectra, strict = canonical(n)
        counts = order_counts(n, strict)
        free = max((pair[0] for pair in counts.values()), default=0)
        fixed = max((pair[1] for pair in counts.values()), default=0)
        print(f"{n} {total:8} {total-2:11} {spectra:8} {len(strict)*factorial(n):15} "
              f"{len(strict):10} {len(set(strict.values())):15} {free or '-':>5} {fixed or '-':>6}")
        if n == 5:
            assert counts[witness] == (free, fixed) == (30, 30)
            assert direct_permutations(5, witness) == strict[witness]
        if n == 6:
            print(f"\nFive-author optimum: {witness:#010x} {pivotal(5, witness)}  {describe(witness)}")
            six_examples(strict, counts)
    seven_example()


if __name__ == "__main__":
    main()
