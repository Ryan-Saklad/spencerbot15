"""Full repetition-free author questionnaire. Integer certificates for Appendix C.3."""

from functools import cache
from math import comb, factorial

K = 1024
CUT = 28
FACT = tuple(map(factorial, range(K + 1)))


def choose(n: int, i: int) -> int:
    return 0 if i < 0 or i > n else comb(n, i)


def derangements() -> list[int]:
    ds = [1, 0]
    for n in range(2, K + 1):
        ds.append((n - 1) * (ds[-1] + ds[-2]))
    return ds


D = derangements()


@cache
def free(n: int, a: int) -> int:
    """Bijections on n labels with n-a specified fixed points prohibited."""
    if a >= n:
        return FACT[n]
    if a == 0:
        return D[n]
    return free(n, a - 1) + free(n - 1, a - 1)


@cache
def whole(m: int, n: int) -> int:
    return choose(K - m, n - m) * free(n, m)


def peak(j: int, r: int, d: int) -> int:
    """Maximize the relaxed j-th term over all m >= CUT by adjacent ratios."""
    t = 2 * j - d
    if t > r + j or r + j < CUT:
        return 0
    lo, hi = max(CUT, j), r + j
    while lo < hi:
        m = (lo + hi) // 2
        if (r + j - m) * (2 * m + 1) * (2 * m + 2) >= (
            (K - m) * (2 * m + 1 - t) * (2 * m + 2 - t)
        ):
            lo = m + 1
        else:
            hi = m
    return comb(2 * lo, t) * comb(K - lo, r + j - lo) * FACT[r - j + d]


def rivals(m: int, r: int, d: int, base: int) -> int:
    """For odd budgets exclude a lone typo and the isolated four-cycle."""
    ans = base
    for j in range(1, min(K - r, r + d, m) + 1):
        t = 2 * j - d
        n = r + j
        if n < m:
            continue
        if t == 1 and m <= 2:
            internal = 0 if m == 1 else 3
            inside = choose(K - m, n - m) * free(r, m - 1)
            outside = choose(K - m - 1, n - m - 1) * free(r, m)
            ans += internal * max(inside, outside)
            ans += (2 * m - internal) * choose(K - m - 1, n - m - 1) * free(r, m)
        else:
            u = max(0, t - m)
            ans += comb(2 * m, t) * choose(K - m - u, n - m - u) * free(n - t, m)
    return ans


def odd_pair(r: int, base: list[int]) -> tuple[int, int]:
    """Exact lists at one typo and at a disagreement by transposition."""
    single = base[0] + comb(K - 2, r - 1) * D[r + 1] // r
    cycle = base[2] + comb(K - 2, r - 1) * (4 * free(r, 1) - 2 * D[r - 1])
    return single, cycle


def check() -> None:
    base = [sum(whole(m, n) for n in range(2)) for m in range(CUT)]
    for r in range(2, 769):
        for m in range(CUT):
            base[m] += whole(m, r)
        single, cycle = odd_pair(r, base)
        assert single > cycle if r < 512 else cycle > single
        for d, best in enumerate((base[0], max(single, cycle))):
            for m in range(1, CUT):
                bound = rivals(m, r, d, base[m])
                assert bound < best, (r, d, m, bound / best)
            tail = choose(K - CUT, r - CUT) * FACT[r] + sum(
                peak(j, r, d) for j in range(1, min(K - r, r + d) + 1)
            )
            assert tail < best, (r, d, "tail", tail / best)
        if r == 2:
            assert (base[0], base[1], single) == (523777, 1024, 524799)
    print("1,534 sharp list sizes certified for 1,024 authors.")
    print("Even allowances 4 to 1,536: unanimous records only.")
    print("Odd allowances 5 to 1,023: a single typo only.")
    print("Odd allowances 1,025 to 1,537: one alternating four-cycle only.")
    print("Four errors: 523,777 unanimous, 1,024 after one typo.")
    print("Five errors: 523,777 unanimous, 524,799 after one typo.")


if __name__ == "__main__":
    check()
