// Computer-assisted disproof of the strictly increasing A218976 conjecture.
// C++17 with signed 128-bit integers. See README.md for the proof and size bounds.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>

namespace {
using Int = std::int64_t;
using Wide = __int128_t;
constexpr int count = 58;
constexpr Wide scale = Wide{1} << 65;
constexpr Int last = 533792964192497;
constexpr Int limit = 59604644775390625;  // 5^24

void require(bool ok, const char *error) {
    if (!ok) {
        std::cerr << "FAIL: " << error << '\n';
        std::exit(EXIT_FAILURE);
    }
}

Int digit_sum(Int n) {
    Int sum = 0;
    while (n > 0) {
        sum += n % 5;
        n /= 5;
    }
    return sum;
}

struct Certificate {
    std::array<Int, count + 1> a{};
    std::array<Wide, count + 1> slope{};
    Int blocks = 0;

    // v_5((k+9)!) - 1 minus the first i floor terms.
    Int residual(int i, Int k) const {
        Int r = (k + 9 - digit_sum(k + 9)) / 4 - 1;
        for (int p = 1; p <= i; ++p) r -= k / a[p];
        return r;
    }

    void read_witnesses() {
        for (int i = 1; i <= count; ++i) {
            Int row, k;
            require(bool(std::cin >> row >> a[i] >> k), "missing row");
            require(row == i && a[i-1] < a[i] && a[i] <= last, "denominator");
            require(0 <= k && k < limit, "witness size");
            slope[i] = slope[i-1] + (4 * scale + a[i] - 1) / a[i];
            require(slope[i] < scale, "reciprocal sum");
            if (a[i] == a[i-1] + 1) {
                require(k == 0, "use zero for an adjacent pair");
            } else {
                const Int r = residual(i-1, k);
                require(k > 0 && r > 0 && k / r + 1 == a[i], "minimality");
            }
            const Int expected = (i == 5 || i == count) ? 2 : 1;
            require(a[i] % 5 == expected, "residue");
        }
        std::string trailing;
        require(!(std::cin >> trailing) && std::cin.eof(), "extra or malformed data");
        require(a[count] == last, "wrong final value");
    }

    // Cover N = k+9 in [base, base+width). The width is a positive
    // power of five and divides base. The maximum digit sum is at the right.
    void cover(Int base, Int width, Int max_digits) {
        ++blocks;
        const Int lo = std::max<Int>(10, base) - 9;
        const Int hi = base + width - 10;
        if (hi < lo) return;

        // Bound the first i floors by their slopes, the rest by values at hi.
        // Each test bounds the entire block. Trying fewer splits is safe.
        Int offset = 1 - max_digits;
        for (int i = count; i >= 0; --i) {
            if ((scale - slope[i]) * lo + scale * offset >= 0) return;
            if (i == 0 || a[i] < width) break;
            offset -= 4 * (hi / a[i]);
        }

        if (width == 5) {
            // v_5(N!) is constant here, all floor terms are nondecreasing.
            require(residual(count, hi) >= 1, "inadmissible prefix");
            return;
        }
        for (int b = 0; b < 5; ++b) {
            cover(base + b * (width / 5), width / 5, max_digits - 4 + b);
        }
    }

    void check_all() {
        Int width = 5;
        for (int j = 1; j < 24; ++j, width *= 5) {
            for (int b = 1; b <= 4; ++b) cover(b * width, width, b + 4*j);
        }
        const Wide gap = scale - slope[count];
        require(width == limit && gap > 0, "tail parameters");
        require(gap * (limit - 9) >= scale * (4 * 25 - 1), "infinite tail");
        std::cout << "Checked " << count << " greedy choices and " << blocks
                  << " blocks. Tail from N = 5^24, slope gap " << Int(gap) << "/2^65.\n"
                  << "a(58) = " << a[count] << " = 2 (mod 5).\n";
    }
};
}  // namespace

int main() {
    Certificate cert;
    cert.read_witnesses();
    cert.check_all();
}
