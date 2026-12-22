"""Exhaustive adaptive recount checks. Python 3.13, standard library only.

Each hidden byline is a permutation. An answer not agreeing with that byline
costs one error. Explore every legal transcript, including mistakes during a
recount, and check the actual cost separately for each number of errors.
"""

from functools import cache
from itertools import permutations

type Order = tuple[int, ...]
type Costs = tuple[int, ...]
type Questions = tuple[tuple[int, int], ...]


def bound(k: int, q: int, e: int) -> int:
    """Optimal universal baseline, before charging the errors actually made."""
    return (e // 2 + e % 2) * min(k, 2 * q) + (q if e % 2 == 0 else 0)


def verify(menu: tuple[Order, ...], e: int, reverse: int = 0) -> tuple[int, int, int]:
    n = len(menu[0])
    # A row contains the k direct and then the k inverse answers.
    rows = tuple(p + tuple(p.index(x) for x in range(n)) for p in menu)
    whole = tuple(range(len(rows)))

    @cache
    def tree(indices: tuple[int, ...]) -> tuple[int, int]:
        """Solve the noiseless tree problem, breaking ties in mixed directions."""
        if len(indices) < 2:
            return 0, -1
        options = []
        side = (len(indices) + reverse) % 2
        for question in range(2 * n):
            parts = [
                tuple(i for i in indices if rows[i][question] == answer)
                for answer in range(n)
            ]
            if indices not in parts:
                depth = 1 + max(tree(part)[0] for part in parts)
                options.append((depth, int(question // n != side), question))
        depth, _, question = min(options)
        return depth, question

    q = tree(whole)[0]
    threshold_cost = (e // 2 + e % 2) * n + (q if e % 2 == 0 else 0)
    small = (e + 1) * q < threshold_cost
    baseline = bound(n, q, e)
    assert baseline == min((e + 1) * q, threshold_cost)
    leaves = 0
    wrong_direction = 0
    worst = [[-1] * (e + 1) for _ in rows]

    def finish(costs: Costs, used: int) -> None:
        nonlocal leaves
        (true,) = (i for i, c in enumerate(costs) if c <= e)
        lies = costs[true]
        assert used <= baseline + lies
        worst[true][lies] = max(worst[true][lies], used)
        leaves += 1

    def add(costs: Costs, question: int, answer: int) -> Costs:
        return tuple(
            c + int(row[question] != answer) for c, row in zip(costs, rows, strict=True)
        )

    def recount(costs: Costs, used: int, question: int) -> None:
        if sum(c <= e for c in costs) == 1:
            finish(costs, used)
            return
        for a in range(n):
            other = add(costs, question, a)
            if min(other) <= e:
                recount(other, used + 1, question)

    def inspect(costs: Costs, used: int, high: Questions) -> None:
        """Run the noiseless tree up to a leaf or contradiction, then fill."""
        nonlocal wrong_direction
        matches = tuple(i for i in whole if all(rows[i][q] == a for q, a in high))
        if (small or e % 2 == 0) and len(matches) > 1:
            question = tree(matches)[1]
            amount = e + 1 if small else e // 2 + 1
            batch(costs, used, high, (), question, amount, ())
            return
        if small or e == 0:
            finish(costs, used)
            return
        pairs = tuple((q, a) if q < n else (a, q - n) for q, a in high)
        positions = {x for x, _ in pairs}
        names = {y for _, y in pairs}
        if len(positions) == len(high):
            pending = tuple(i for i in range(n) if i not in positions)
        else:
            assert len(names) == len(high)
            wrong_direction += 1
            pending = tuple(i + n for i in range(n) if i not in names)
        assert pending
        batch(costs, used, high, pending, pending[0], e // 2 + e % 2, ())

    def batch(
        costs: Costs,
        used: int,
        high: Questions,
        pending: Order,
        question: int,
        target: int,
        history: Order,
    ) -> None:
        for a in range(n):
            new = add(costs, question, a)
            if min(new) > e:
                continue
            if history.count(a) + 1 < target:
                batch(new, used + 1, high, pending, question, target, history + (a,))
            elif not pending:
                inspect(new, used + 1, high + ((question, a),))
            elif len(pending) > 1:
                batch(new, used + 1, high, pending[1:], pending[1], target, ())
            else:
                candidates = [i for i in whole if new[i] <= e]
                assert 1 <= len(candidates) <= 2
                excess = used + 1 - n * target - len(high)
                assert 0 <= excess <= min(new)
                if len(candidates) == 1:
                    finish(new, used + 1)
                else:
                    i, j = candidates
                    assert new[i] + new[j] >= e + 1 + excess
                    distinguish = next(q for q in range(n) if rows[i][q] != rows[j][q])
                    recount(new, used + 1, distinguish)

    inspect((0,) * len(menu), 0, ())
    if len(menu) == len(tuple(permutations(range(n)))):
        for w in worst:
            assert all(max(w[: t + 1]) == baseline + t for t in range(e + 1))
    return leaves, wrong_direction, q


def examples(n: int) -> int:
    """The sharp menus. At q=n-1 the transpositions already force the lower bound."""
    names = tuple(range(n))
    cases = 0
    for q in range(1, n):
        menus = {tuple(i ^ shift for i in names) for shift in names}
        if q == 1:
            cliques: list[Order] = []
            asked: Order = (0,)
        else:
            m = min(q, n - q - 1)
            if 2 * q == n:
                m = q
            cliques = [names[2 * j : 2 * j + 2] for j in range(m)]
            if 2 * q > n:
                cliques.append(names[2 * m :])
            asked = tuple(x for c in cliques for x in c[:-1])
            for clique in cliques:
                for i in clique:
                    for j in clique:
                        if i < j:
                            order = list(names)
                            order[i], order[j] = order[j], order[i]
                            menus.add(tuple(order))
        assert len(asked) == q
        assert len({tuple(row[x] for x in asked) for row in menus}) == len(menus)
        for e in range(7):

            def minimum(a: int, size: int, groups: list[Order]) -> int:
                if size == 1:
                    return a
                return sum(len(c) * ((a + 1) // 2) - a % 2 for c in groups)

            assert minimum(e + 1, q, cliques) == bound(n, q, e)
            size = e * min(2 * q, n) + q
            assert minimum(2 * e + 1, q, cliques) == size
            repeat = (
                tuple((2 * e + 1) * int(i in asked) for i in names)
                if 2 * q <= n
                else tuple(e + int(i in asked) for i in names)
            )
            assert sum(repeat) == size
            assert (
                min(
                    sum(repeat[i] for i in names if a[i] != b[i])
                    for a in menus
                    for b in menus
                    if a < b
                )
                >= 2 * e + 1
            )
            cases += 1
    return cases


def main() -> None:
    orders = tuple(permutations(range(3)))
    total = reoriented = 0
    for subset in range(1, 64):
        menu = tuple(p for i, p in enumerate(orders) if subset >> i & 1)
        for e in range(4):
            count, flips, _ = verify(menu, e)
            total += count
            reoriented += flips
    print(f"All 63 nonempty three-name menus, e = 0 to 3: {total:,} transcripts.")
    full = tuple(permutations(range(4)))
    for n, roster, e in [(3, orders, 4), (3, orders, 5), (4, full, 2)]:
        count, flips, q = verify(roster, e, 1)
        assert q == n - 1
        reoriented += flips
        print(
            f"All {n}! orders, e = {e}: {count:,} transcripts. Exact cost {bound(n, q, e)} + t."
        )
    assert reoriented > 0
    print(f"Partial matches requiring inverse completion: {reoriented:,}.")
    print(
        f"Sharp examples with 4, 8 or 16 names: {sum(examples(n) for n in (4, 8, 16))} menu and budget pairs."
    )
    print("All adaptive bounds verified for every permitted number of actual errors.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O or -OO.")
    main()
