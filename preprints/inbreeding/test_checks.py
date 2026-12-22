"""Independent enumerations for the local checks. Run pytest in this directory."""

from fractions import Fraction as F
from itertools import product
from math import prod

import checks as c


def family(i: int, r: F, e: F) -> tuple[F, F, F]:
    v = e + (1 - e) * r
    w = 1 - e + e * r
    v2 = e + (1 - e) * r * r
    w2 = 1 - e + e * r * r
    zero = v2**i * w2 ** (2 - i)
    one = 2 * (v**i * w ** (2 - i) - zero)
    return zero, one, 1 - zero - one


def test_independent_families() -> None:
    for r, e in product((F(1, 10), F(1, 3)), (F(), F(1, 7), F(1, 2))):
        p = c.transition("within", r, e)
        for row, (i, j) in zip(p, c.STATES, strict=True):
            x, y = family(i, r, e), family(j, r, e)
            assert row == tuple(x[u] * y[v] for u, v in c.STATES)


def test_raw_transmissions() -> None:
    """Eight individual edge failures with equiprobable masks at r = 1/2."""
    for rule in c.RULES:
        matrix = c.transition(rule, F(1, 2))
        for row, (i, j) in zip(matrix, c.STATES, strict=True):
            count = [0] * 9
            for x in product((0, 1), repeat=8):
                a, b, h, k = [
                    int(any(x[start : start + size]))
                    for start, size in ((0, i), (2, i), (4, j), (6, j))
                ]
                nxt = (a + b, h + k) if rule == "within" else (a + h, b + k)
                count[c.STATES.index(nxt)] += 1
            assert row == tuple(F(t, 256) for t in count)


def test_ties_end_at_four() -> None:
    for r in (F(1, 10), F(3, 4)):
        sequences = []
        for rule in c.RULES:
            matrix = c.transition(rule, r)
            p = [F(i + j > 0) for i, j in c.STATES]
            vals = []
            for _ in range(4):
                p = [
                    sum((x * y for x, y in zip(row, p, strict=True)), F())
                    for row in matrix
                ]
                vals.append(p[8])
            sequences.append(vals)
        w, x = sequences
        assert w[:3] == x[:3] and w[3] < x[3]


def test_neutral_marker() -> None:
    for rule in c.RULES:
        law = {tuple(range(4)): F(1)}
        for generation in range(1, 6):
            updated: dict[tuple[int, ...], F] = {}
            for row, wt in law.items():
                for ac, bc, cc, dc in product(range(2), repeat=4):
                    out = (row[ac], row[bc], row[2 + cc], row[2 + dc])
                    if rule == "across":
                        out = (out[0], out[2], out[1], out[3])
                    updated[out] = updated.get(out, F()) + wt / 16
            law = updated
            h = sum(
                (
                    v * sum(row[a] != row[b] for a in range(4) for b in range(a)) / 6
                    for row, v in law.items()
                ),
                F(),
            )
            if rule == "within" or generation == 1:
                assert h == F(2, 3) + F(1, 3 * 2**generation)
            else:
                assert h <= F(2, 3)


def test_survival_powering() -> None:
    for r, e, d in ((F(1, 3), F(1, 11), 11), (F(1, 17), F(), 20)):
        for rule in c.RULES:
            s = c.Survival(rule, r, d, e)
            k = c.transition(rule, r, e)
            v = [F(i + j > 0) for i, j in c.STATES]
            for t in range(9):
                lo, hi = s.interval(t)
                assert lo <= v[-1] ** d * c.UNIT <= hi
                v = [F()] + [
                    sum((a * b for a, b in zip(w, v, strict=True)), F()) for w in k[1:]
                ]


def test_recovery_and_half_temperature() -> None:
    r = F(1, 3)
    e = F(1, 2)
    for rule in c.RULES:
        p = c.transition(rule, r, e)
        assert len(set(p)) == 1
        assert c.expected_time(rule, r, e) == 1 / ((1 + r**2) / 2) ** 4


def test_registry_and_counts() -> None:
    c.verify_counts()
    c.exchange()
    c.registry()
    c.verify_asymptotics()


def test_critical_rates() -> None:
    r = F(1, 10**8)
    for u in [F(1, 10), F(1, 2), F(2), F(10)]:
        mean = c.expected_time("within", r, u * r * r)
        limit = u / prod((1 + u, 1 + u, 3 + u, 3 + u))
        assert abs(r**6 * mean / limit - 1) < F(1, 1000000)


def test_individual_instructions() -> None:
    from random import Random

    import reproduce as lesson

    adults = (
        lesson.Model((1, -1)),
        lesson.Model((-1, -1)),
        lesson.Model((-1, 1)),
        lesson.Model((-1, 1)),
    )
    assert lesson.program(adults) == (lesson.Fit(0), lesson.Fit(1))
    assert lesson.program(adults[2:]) is None
    for rule in c.RULES:
        children = lesson.teach(adults, rule, F(0), F(0), Random(3))
        assert children is not None
        assert lesson.program(children) is not None
        assert all(sum(k > 0 for k in a.logits) == 1 for a in children)
        t, _ = lesson.run(rule, 5, F(1), F(), Random(1), 5)
        assert t == 1
        t, _ = lesson.run(rule, 5, F(), F(), Random(5), 5)
        assert t is None
    fail = (lesson.Model((-1, 1)),) * 4
    assert lesson.teach(fail, "within", F(0), F(1, 2), Random(7)) is None


def test_script_examples() -> None:
    from random import Random

    import reproduce as lesson

    for rule, n, missing in zip(c.RULES, [22, 16], [21, 26], strict=True):
        t, adults = lesson.run(rule, 32, F(1, 4), F(), Random(1), 1000)
        assert t == n
        assert all(a.respond(missing) is None for a in adults)
        assert all(a.poem(Random(1)) for a in adults)


def test_tables() -> None:
    medians = [
        (10, 0, 26, 140),
        (20, 0, 421, 43046),
        (50, 0, 16976, 74909932),
        (100, 0, 275048, 20064165678),
        (1000, 0, 2783043530, 2090798692726751598),
        (100, 20000, 1227779, 7037221429),
        (100, 10000, 1047805, 3131419835),
    ]
    for r, den, w, x in medians:
        e = F(1, den) if den else F()
        for rule, expected in zip(c.RULES, (w, x), strict=True):
            assert c.Survival(rule, F(1, r), 10_000, e).median() == expected
