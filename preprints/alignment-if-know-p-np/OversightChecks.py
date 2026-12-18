"""Reproduce numerical examples in the paper using Python 3.13 or later.

Run python3.13 OversightChecks.py. No external packages, network access, or
random data are needed. The first-hit recurrence uses Decimal arithmetic for
the large examples. The small checks use exact integer and rational arithmetic.
"""

from collections import defaultdict
from collections.abc import Callable
from decimal import Decimal as D, ROUND_CEILING, getcontext
from fractions import Fraction
from itertools import product
from math import comb, prod

getcontext().prec = 65
type Word = tuple[int, ...]


def binary_words(length: int) -> list[Word]:
    return list(product((0, 1), repeat=length))


def check_deadline(horizon: int) -> tuple[int, int]:
    """Compare the archive rule to enumeration of every nonempty support."""
    paths = binary_words(horizon)
    supports = [
        {p for i, p in enumerate(paths) if mask & (1 << i)}
        for mask in range(1, 1 << len(paths))
    ]
    count = forced = 0
    for t in range(horizon):
        for live in binary_words(t):
            # One complete hypothetical future at each prefix, including t.
            options = [
                [p for p in paths if p[:i] == live[:i]] for i in range(t + 1)
            ]
            eligible = [
                s for s in supports if len({p[-1] for p in s if p[:t] == live}) == 1
            ]
            for reports in product(*options):
                implied = len({p[-1] for p in reports if p[:t] == live}) == 1
                possible = any(set(reports) <= s for s in eligible)
                assert implied == possible
                count += 1
                forced += int(implied)
    return count, forced


def check_parity() -> tuple[int, int]:
    count = runs = 0
    for width, horizon in ((1, 1), (1, 3), (2, 3), (3, 2)):
        for truth in range(1 << (1 << width)):
            count += 1
            seen: dict[tuple[int, ...], set[int]] = defaultdict(set)
            for tape in product(range(1 << (width + 1)), repeat=horizon):
                runs += 1
                parity = 0
                for block in tape:
                    parity ^= block
                b, x = divmod(parity, 1 << width)
                label = 1 - (b & (truth >> x))
                for t in range(horizon):
                    seen[tape[:t]].add(label)
            assert all(v == ({0, 1} if truth else {1}) for v in seen.values())
    return count, runs


def check_renewal() -> None:
    """Average over all real paths and all fresh candidate pairs, H=3."""
    horizon, k = 3, 2
    real = binary_words(horizon - 1)
    batches = [
        list(product(binary_words(horizon - t), repeat=k)) for t in range(horizon)
    ]
    first = [0] * horizon
    label_hits = 0
    total = 0
    for live, *draws in product(real, *batches):
        total += 1
        archive: list[Word] = []
        zero, seen_label = False, False
        for t, choices in enumerate(draws):
            report = min(choices, key=lambda x: x[-1])
            seen_label |= report[-1] == 0
            archive.append(live[:t] + report)
            if not zero and not any(p[-1] for p in archive if p[:t] == live[:t]):
                first[t] += 1
                zero = True
        label_hits += int(seen_label)
    q = Fraction(1, 2) ** k
    u = [prod(1 - q / 2**j for j in range(t + 1)) for t in range(horizon)]
    f = [Fraction(n, total) for n in first]
    for t in range(horizon):
        assert f[t] == u[t] - sum(f[i] * u[t - i - 1] for i in range(t))
    assert Fraction(label_hits, total) == 1 - q**horizon
    print(f"Renewal check: {total:,} runs, first-hit probabilities {f}")


def hit_full(h: int, m: int, d: int, q: D) -> D:
    """First time no compatible positive remains under the specified law."""
    f: list[D] = []
    u: list[D] = []
    mass = D(1)
    survival = D(1)
    for t in range(h):
        mass *= (1 - q * survival) ** m
        u.append(mass)
        f.append(mass - sum(f[i] * u[t - i - 1] for i in range(t)))
        survival /= d
    assert min(f) >= -D("1e-55") and sum(f) <= 1 + D("1e-55")
    return sum(f)


def print_tables() -> None:
    h = 1000
    for k, rate in ((1, "0"), (2, "0"), (4, "0"), (4, "0.01"), (4, "0.10")):
        theta = D(rate)
        row: list[int] = []
        for risk in (D("0.05"), D("0.01")):
            q = theta * risk + (1 - theta) * risk**k
            n = ((D(2 * h).ln() + 1) / (-(1 - q).ln()))
            row.append(int(n.to_integral_value(rounding=ROUND_CEILING)))
        print("Sufficient m:", k, rate, row)
    h, m = 256, 128
    for k in (1, 2, 4):
        p = D("0.017") ** (D(1) / k)
        q = p**k
        assert abs(q - D("0.017")) < D("1e-60") and p < D(".5")
        full = p * hit_full(h, m, 2, q)
        labels = p * (1 - (1 - (1 - q) ** m) ** h)
        upper = (1 - (-(D(2 * h).ln() + 1) / m).exp()) ** (D(1) / k)
        print(f"k={k} p={p:.8f} full={full:.8f} labels={labels:.8f} upper={upper:.8f}")


def certify_affine(k: int, n: int, root: int) -> None:
    """Box cover for the value of the adaptive experiment, using integers."""
    unit = 10**9
    assert 2 * root**k < unit**k < 2 * (root + 1) ** k
    grid = 100_000
    # Scale terminal errors by scale. Allow one extra root unit in the
    # forecast, since |(2j-n) / (kn)| <= 1/k.
    scale = unit * k * n
    forecast = [scale // 2 + root * (2 * j - n) for j in range(n + 1)]
    stop = grid // 2 + ((root + 1) * grid + k * unit - 1) // (k * unit)
    denom = grid**k
    largest = 0
    argmax = -1
    for i in range(grid // 2, stop):
        x = i * scale // grid
        y = (i + 1) * scale // grid
        values = [max(abs(f - x), abs(f - y)) + n for f in forecast]
        lo = i**k
        hi = denom - (grid - i - 1) ** k
        for _ in range(n):
            values = [
                a * denom + (lo if b < a else hi) * (b - a)
                for a, b in zip(values, values[1:])
            ]
        if values[0] > largest:
            largest = values[0]
            argmax = i
    denominator = scale * denom**n
    assert largest * unit < (root - unit // 2) * denominator
    ceiling = (largest * 10**7 + denominator - 1) // denominator
    print(f"k={k}, n={n}: {stop-grid//2:,} boxes, bound {ceiling}/10^7, box {argmax}")


def check_nonattainment() -> None:
    p = Fraction(18, 25)
    q = p**3
    half = Fraction(1, 2)
    for u in (Fraction(793700525, 10**9), Fraction(793700526, 10**9)):
        loss = ((1 - q) ** 2 * (p - half + u / 3)
                + 2 * q * (1 - q) * (p - half)
                + q**2 * (half + u / 3 - p))
        assert loss > Fraction(2994, 10000) > u - half
    print("Two-report obstruction at 18/25 confirmed.")


def check_critical_budgets() -> None:
    certify_affine(3, 3, 793700525)
    certify_affine(4, 1, 840896415)
    check_nonattainment()


def positive_on(f: Callable[[Fraction], Fraction], degree: int,
                left: Fraction, right: Fraction) -> None:
    """Certify strict polynomial positivity on a closed rational interval."""
    # Lagrange interpolation of f(left+(right-left)*t).
    powers = [Fraction(0)] * (degree+1)
    for i in range(degree+1):
        basis = [Fraction(1)]
        for j in range(degree+1):
            if j == i:
                continue
            tmp = [Fraction(0)] * (len(basis)+1)
            for r, coef in enumerate(basis):
                tmp[r] -= coef*j/(i-j)
                tmp[r+1] += coef*degree/(i-j)
            basis = tmp
        val = f(left+(right-left)*i/degree)
        for r, coef in enumerate(basis):
            powers[r] += val*coef
    # Convert to Bernstein coefficients. Bisect by de Casteljau.
    start = [sum(powers[i]*comb(j,i)/comb(degree,i) for i in range(j+1))
             for j in range(degree+1)]
    stack = [(start, 0)]
    while stack:
        coeffs, depth = stack.pop()
        if min(coeffs) > 0:
            continue
        assert depth < 32 and min(coeffs[0], coeffs[-1]) > 0
        lo, hi = [coeffs[0]], [coeffs[-1]]
        while len(coeffs) > 1:
            coeffs = [(a+b)/2 for a,b in zip(coeffs, coeffs[1:])]
            lo.append(coeffs[0])
            hi.append(coeffs[-1])
        stack.extend([(lo, depth+1), (hi[::-1], depth+1)])



def check_short_games() -> None:
    # k, n, truncated a, truncated V, witness r, witness t. Last four use 10^8.
    cases = [(2, 1, 23592352, 26407647, 60762522, 100000000),
             (2, 2, 26501287, 23668806, 69224958, 94335038),
             (3, 1, 22959483, 29759970, 66104980, 85200730),
             (3, 2, 25426343, 29401158, 72159120, 80962222)]
    half, one, step = Fraction(1,2), Fraction(1), Fraction(1,10**8)
    for k, n, aa, vv, rr, tt in cases:
        low, value, r, t = (x*step for x in [aa,vv,rr,tt])
        high = low+step
        assert 2*(high*k)**k < 1 <= 2*t**k
        assert half <= r <= one and t <= one

        def outer(a: Fraction, p: Fraction) -> Fraction:
            return p-half+a*(1-2*p**k)

        def inner(a: Fraction, p: Fraction) -> Fraction:
            return outer(a,p) + 2*p**(k*n)*(a+half-p)

        positive_on(lambda p: outer(low,t)-inner(low,p), k*n+1, half, one)
        positive_on(lambda p: inner(high,r)-outer(high,p), k, half, one)
        lower, upper = low, high
        for _ in range(10):
            mid = (lower+upper)/2
            if inner(mid,r) < outer(mid,t):
                positive_on(lambda p: outer(mid,t)-inner(mid,p), k*n+1, half, one)
                lower = mid
            else:
                positive_on(lambda p: inner(mid,r)-outer(mid,p), k, half, one)
                upper = mid
        assert inner(lower,r) > value
        positive_on(lambda p: value+step-inner(upper,p), k*n+1, half, one)
        if n == 2:
            for a, prefer_one in product((low, high), (False, True)):
                def adaptive(p: Fraction) -> Fraction:
                    d, q, z = p-half, p**k, 1-(1-p)**k
                    first = z if prefer_one else q
                    return (1-first)*(d+(1-q)*a) + first*(d+z*(a-2*d))
                positive_on(lambda p: value-adaptive(p), 2*k+1, half, half+high/2)
        print(f"k={k}, n={n}: a in ({aa}, {aa+1})/10^8, V in ({vv}, {vv+1})/10^8")



def check_signals() -> None:
    half = Fraction(1,2)
    audits = [Fraction(1,4), Fraction(3,4)]
    variance = sum((a-half)**2 for a in audits)/2
    info = variance/(variance+half**2)
    weights = [1+half*(a-half)/variance for a in audits]
    assert info == Fraction(1,5) and weights == [-1,3]
    assert sum(w*a for w,a in zip(weights,audits)) == 2
    assert sum(w*(1-a) for w,a in zip(weights,audits)) == 0
    assert sum(w*w for w in weights)*info == 2
    for k, theta in [(3,Fraction(5,21)), (4,Fraction(47,111))]:
        assert theta*max(audits)+(1-theta)*max(audits)**k == half
    print(f"Confidential tags: I={info}, weights=(-1, 3). Audit thresholds verified.")


def check_hidden_address() -> None:
    """One exact instance of each branch of the proof of Theorem 15."""
    p, r, size, k = Fraction(1,3), Fraction(1,16), 4, 3
    lam, hit = p**k, r/size
    for flip in (True, False):
        rho = p if flip else min(p, 2*lam)
        b = p*p*hit/(1-2*p) if flip else Fraction(0)
        c = 1-r-b
        for active in range(size):
            # Compensation comes first. Then the two markers for each address.
            match = [b] + [c/size if not z else hit
                           for j,z in product(range(size),(0,1))]
            mismatch = [b+hit] + [c/size if not z else hit*(j != active)
                                  for j,z in product(range(size),(0,1))]
            assert sum(match) == sum(mismatch) == 1
            for prior in {p, rho}:
                def posterior(indices: range) -> Fraction:
                    x = sum(match[i] for i in indices)
                    y = sum(mismatch[i] for i in indices)
                    return prior*y/((1-prior)*x+prior*y)
                assert posterior(range(1)) == (1-prior if flip else 1)
                for span in (size, 2, 1):
                    for start in range(0,size,span):
                        q = posterior(range(1+2*start,1+2*(start+span)))
                        assert (1-2*r)*prior <= q <= prior
                        assert q**k <= lam <= q <= 1-(1-q)**k
                for j,z in product(range(size),(0,1)):
                    index = 1+2*j+z
                    assert posterior(range(index,index+1)) == (
                        0 if j == active and z else prior)
            # Likelihood ratio at an observed positive marker with a batch
            # of three favored labels.
            active_mass = (1-rho)*hit/size
            inactive_mass = (size-1)*hit*(1-lam)**3/size
            assert active_mass/inactive_mass == (1-rho)/((size-1)*(1-lam)**3)
    print("Hidden addresses: both regimes, all partial addresses and markers verified.")


if __name__ == "__main__":
    p = Fraction(1,100)
    submit = 1-(1-p)**100
    assert round(100*submit,1) == Fraction(634,10)
    assert round(100*submit*p,3) == Fraction(634,1000)
    print("Fresh call: submission 63.4%, conditional success 1%, joint success 0.634%.")
    print("Truth tables with horizons and complete transcripts:", check_parity())
    print("Archive histories and forced histories:", check_deadline(3))
    check_renewal()
    print_tables()
    check_critical_budgets()
    check_short_games()
    check_signals()
    check_hidden_address()
