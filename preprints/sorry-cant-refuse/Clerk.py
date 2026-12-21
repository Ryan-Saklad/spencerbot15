"""Quadratic-field checks for the one-bit filing rule. All signs are exact.

The first argument of 'linear' is the coefficient of R. Directly verify
the overlap at every deadline and the cost of each individual entry.
"""

from dataclasses import dataclass
from math import isqrt

type Affine = tuple[int, int]


def sign(a: int) -> int:
    return (a > 0) - (a < 0)


@dataclass(frozen=True)
class Loss:
    N: int
    A: int
    B: int

    @property
    def disc(self) -> int:
        return self.B**2 + 4 * self.A * self.N

    def floor(self) -> int:
        return (isqrt(self.disc) - self.B) // (2 * self.A)

    def linear(self, a: int, b: int) -> int:
        """Sign of aR+b, using the radical formula."""
        c = 2 * self.A * b - self.B * a
        if c == 0 or a == 0 or sign(c) == sign(a):
            return sign(c + a)
        return sign(a) * sign(a * a * self.disc - c * c)

    def quad(self, a: int, b: int, c: int) -> int:
        return self.linear(b * self.A - a * self.B, c * self.A + a * self.N)

    def test(self, m: int, z: Affine) -> int:
        """Sign of D_m evaluated on the actual proposed marked tail."""
        a, b = z
        return self.quad(
            self.N * a * a - 2 * m * a,
            2 * self.N * a * b - 2 * m * b + m * m + m,
            self.N * (b * b - m),
        )

    def residue(self, m: int) -> Affine:
        return 1, -(self.floor() // m) * m


def test_deadline(k: int) -> tuple[list[int], int, int]:
    t, r = divmod(k, 3)
    s = 1 << t
    N = 1 << k
    m0 = (1 + (r == 2)) * s * s
    root = Loss(N, N // m0 - 2, m0 + 1)
    assert isqrt(root.disc) ** 2 < root.disc
    assert root.linear(1, -root.floor()) == 1
    assert root.linear(-1, root.floor() + 1) == 1
    assert root.linear(1, -s) == (1 if r == 2 else -1)
    grid = [1 << i for i in range(k)]
    # Verify the global optimum by a direct scan of all competing cutoffs.
    tight = [k - j for j, m in enumerate(grid) if root.quad(N // m - 2, m + 1, -N) == 0]
    assert tight == [t + (r > 0)]
    assert all(root.quad(N // m - 2, m + 1, -N) >= 0 for m in grid)
    bad = {m for m in grid if root.test(m, root.residue(m)) < 0}
    assert 1 in bad
    if r == 2:
        assert bad == {m for m in grid if m <= s}
    # Construct the legal tail sequence bottom-up. At the first bad
    # level mark every time in that tail.
    plan: dict[int, Affine] = {1: (0, 1)}
    for m in grid[1:] + [N]:
        if m not in bad:
            plan[m] = root.residue(m)
        else:
            slope, offset = plan[m // 2]
            plan[m] = slope, offset + m // 2
    assert plan[N] == (1, 0)
    cost = 0
    used = []
    # Every increment is one Bernoulli probability times its atom mass.
    for m in grid:
        z = plan[m]
        assert root.test(m, z) >= 0
        a, b = plan[2 * m][0] - z[0], plan[2 * m][1] - z[1]
        assert root.linear(a, b) >= 0 and root.linear(-a, m - b) >= 0
        if a != 0:
            cost += 2 * m
            used.append(m)
        elif b not in (0, m):
            # b/m has reduced denominator m divided by the low bit of b.
            cost += 2 * (m - (b & -b))
            used.append(m)
    assert set(used) == {m for m in bad if 2 * m not in bad}
    assert cost == 1 + sum(bad)
    return sorted(bad), cost, len(used)


def main() -> None:
    for k in range(18, 385):
        bad, cost, runs = test_deadline(k)
        if k <= 27 or k in (36, 48, 72, 96, 192, 384):
            print(f"K={k} bad={bad} expected={cost}/2^{k} random entries={runs}")
    print("All 367 horizons passed. Each checked at every deadline.")


if __name__ == "__main__":
    main()
