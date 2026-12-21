// Exact integer certificate for the optimal one-bit log at BB(5).
// C++17 with GMP and GMPXX. No floating point, no saved input.
// Also works at any horizon K = 3t or 3t+1 with t >= 6.
#include <gmpxx.h>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>

using Z = mpz_class;

static Z power(unsigned long e) { return Z(1) << e; }
static void require(bool b, const char* why) {
    if (!b) throw std::runtime_error(why);
}

int main(int argc, char** argv) {
    const unsigned long K = argc == 1 ? 47176870UL : std::stoul(argv[1]);
    require(K >= 18 && K % 3 < 2 && K <= 100000000UL, "Unsupported horizon");
    const auto t = K/3;
    const auto binding = t + K%3;
    const unsigned long precision = 96;
    const Z unit = power(precision);
    const Z N = power(K);
    const Z m0 = power(2*t);
    const Z A = power(binding)-2;
    const Z B = m0+1;
    // Integer bracket for the positive root of A r^2 + B r = N.
    const Z d = (B*B+4*A*N) << (2*precision);
    const Z X = (sqrt(d) - B*unit)/(2*A);
    const Z rhs = N*unit*unit;
    require((A*X + B*unit)*X < rhs &&
        (A*(X+1)+B*unit)*(X+1) > rhs, "Root bracket failed");
    require(2*N*X > m0*m0*unit && N*(X+1) < 2*m0*m0*unit, "Wrong binding level");
    require(X+1 < power(t)*unit, "Root exceeds size range");
    std::cout << "K=" << K << " t=" << t << " binding=" << binding << "," << K << "\n";
    std::cout << "R in [X/2^96,(X+1)/2^96], low 160 bits of X (hex): "
              << std::hex << Z(X%power(160)) << std::dec << "\n";
    int high = -1, last = -1;
    Z cost = 1;
    unsigned long skipped = 0, checked = 0;
    std::cout << "Failing exponents:";
    for (unsigned long j=0; j<t; ++j) {
        // m = 2^j. Keep the leading binary position of floor(R) mod m.
        if (j && mpz_tstbit(X.get_mpz_t(), precision+j-1)) high = static_cast<int>(j-1);
        if (2*high >= static_cast<int>(j)) {
            // R mod m is already at least sqrt(m).
            ++skipped;
            continue;
        }
        ++checked;
        const Z m = power(j);
        const Z a = X%(m*unit), b = a+1;
        const Z gap = m*unit*unit;
        if (a*a >= gap) continue;
        // Need the sign of (N-R)(c^2-m)+R(m-c)^2, c = R mod m.
        const Z lower = (N*unit-X)*(a*a-gap) + X*(m*unit-b)*(m*unit-b);
        if (lower >= 0) continue;
        const Z upper = (b*b < gap ? Z(N*unit-X-1) : Z(N*unit))*(b*b-gap)
                        + (X+1)*(m*unit-a)*(m*unit-a);
        require(upper < 0, "Increase precision for an unresolved sign");
        last = static_cast<int>(j);
        cost += m;
        std::cout << " " << j;
    }
    require(last >= 0 && skipped+checked==t, "Scan failed");
    std::cout << "\nLeading-bit exclusions=" << skipped
              << " interval checks=" << checked << "\n";
    std::cout << "Last failing mass=2^" << last
              << " minimum expected private tosses=";
    if (mpz_popcount(cost.get_mpz_t())==1)
        std::cout << "2^-" << K-1-last << "\n";
    else
        std::cout << cost << "/2^" << K << "\n";
    if (K == 47176870UL) {
        // Bound the fractional part inclusively within the root bracket.
        // The three low overlaps repair the only small suffixes.
        const Z u = X >> precision;
        const Z frac = X - (u << precision);
        require(26*unit < 100*frac && 100*(frac+1) < 27*unit, "Rounding bracket");
        require(100*X > 78*power(t)*unit, "Slope comparison");
        require(u%8 == 5 && checked == 3 && last == 2 && cost == 8, "Low suffixes");
        for (unsigned long m : {1UL, 2UL, 4UL}) {
            const Z overlap = 1 + u%m;
            require(overlap*overlap >= m, "Small deterministic overlap");
        }
        require(mpz_tstbit(u.get_mpz_t(), t-1), "Leading suffix");
        std::cout << "Deterministic form: 0.26 < R - floor(R) < 0.27, low overlaps 1,2,2, larger suffixes pass\n";
    }
    return EXIT_SUCCESS;
}
