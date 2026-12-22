"""Exact formal power series for the normalized loss rate of one skill."""

from functools import cache
from math import comb

from pedigrees import Graph, mixing

type Links = list[list[tuple[int, int, int, int]]]


def series(g: Graph, n: int) -> tuple[int, ...]:
    """Return [r^j] (r^(-2m)/E[T]) for 0 <= j <= n."""
    h = mixing(g)
    assert h
    full = (1 << len(g)) - 1

    def solve(scaled: bool) -> list[int]:
        links: Links = [[] for _ in range(full + 1)]
        for s in range(1, full + 1):
            one = sum(1 << j for j, v in enumerate(g) if (v & s).bit_count() == 1)
            two = sum(1 << j for j, v in enumerate(g) if v & s == v)
            a = one | two
            u = a if a < full else full - 1
            while u:
                i, j = (u & one).bit_count(), (u & two).bit_count()
                power = i if scaled else 2 * s.bit_count() - i - 2 * j
                if power <= n:
                    links[s].append((u, power, i, j))
                u = (u - 1) & a

        @cache
        def factor(i: int, j: int, t: int) -> int:
            return sum(
                (-1) ** (t - b) * comb(j, b) * comb(i, t - 2 * b)
                for b in range(min(t // 2, j) + 1)
            )

        @cache
        def val(s: int, k: int) -> int:
            answer = int(k == 0)
            for u, p, i, j in links[s]:
                for z in range(min(k - p, i + 2 * j) + 1):
                    coeff = factor(i, j, z)
                    if coeff:
                        answer += coeff * val(u, k - p - z)
            return answer

        return [val(full, k) for k in range(n + 1)]

    v, w = solve(True), solve(False)
    assert w[0] == 1
    result: list[int] = []
    for j in range(n + 1):
        result.append(v[j] - sum(w[k] * result[j - k] for k in range(1, j + 1)))
    return tuple(result)


if __name__ == "__main__":
    from lifetime_search import BEST, COUPLES

    for a in [BEST, BEST[:6] + BEST[:5:-1], COUPLES]:
        print(a, series(a, 8))
