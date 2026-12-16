// Independent preimage search for one-sided decimal expansions.
// Compile with a compiler supporting unsigned __int128 (Clang or GCC).
// Output rows are sorted by depth, denominator, then numerator.
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>

using U = unsigned __int128;
using Point = std::pair<U, U>; // denominator, numerator
using Table = std::map<Point, int>; // first failure (-1 for permanent)

static void require(bool b) {
    if (!b) throw std::runtime_error("invariant failed");
}

static U gcd(U a, U b) {
    while (b) {
        const U c = a % b;
        a = b;
        b = c;
    }
    return a;
}

static std::string digits(U a) {
    if (a < 10) return std::to_string(static_cast<int>(a));
    return digits(a / 10) + static_cast<char>('0' + a % 10);
}

struct Row {
    unsigned a, q, vertical, horizontal;
};

static const Row representatives[] = {
    {1,99,30,2}, {1,33,10,2}, {1,11,10,1}, {1,37,36,1}, {1,27,18,1},
    {1,41,20,1}, {3,41,20,1}, {1,91,12,6}, {1,63,6,6}, {1,39,12,1},
    {1,21,6,2}, {1,13,12,1}, {1,7,3,2}, {7,39,12,1}, {1,73,9,8},
    {1,81,54,1}, {1,51,8,4}, {13,399,18,2}, {1,19,18,1}, {37,399,18,2},
    {7,129,14,3}, {1,23,11,2}, {7,641,64,1}, {11,641,64,1}, {37,1923,64,1},
    {71,1923,64,1}, {7,381,14,6}, {9,251,50,1}
};

static Table initial() {
    Table result;
    for (const auto &row : representatives) {
        unsigned x = row.a;
        for (unsigned j = 0; j < row.horizontal; ++j) {
            unsigned y = x;
            for (unsigned i = 0; i < row.vertical; ++i) {
                require(gcd(y, row.q) == 1);
                require((100 * y / row.q) % 11 != 0);
                require(result.emplace(Point{row.q, y}, -1).second);
                y = (2 * y) % row.q;
            }
            require(y == x);
            x = 10 * x % row.q;
        }
    }
    for (const auto &p : result) {
        const auto [q, a] = p.first;
        require(result.count({q, 2 * a % q}) && result.count({q, 10 * a % q}));
    }
    require(result.size() == 1048);
    return result;
}

// q is positive. If the tail is known to fail at time h, a new first
// pair cannot prolong that life. Otherwise test one full residue orbit.
// The iteration guard is a hard error, never a survival criterion.
static int lifetime(U a, U q, int h) {
    require(a < q && q <= (~U(0)) / 100);
    U odd = q;
    int pre = 0;
    while (odd % 2 == 0) {
        ++pre;
        odd /= 2;
    }
    U start = 0;
    for (int t = 0; t < 10000; ++t) {
        if (t == h) return t;
        if (t == pre) start = a;
        if (t > pre && a == start) return h;
        if ((100 * a / q) % 11 == 0) return t;
        a = (2 * a) % q;
    }
    throw std::runtime_error("residue cycle not closed");
}

int main() {
    const Table roots = initial();
    Table now = roots;
    std::size_t total = 0, permanent = 0;
    int last = -1;
    for (int depth = 0; !now.empty(); ++depth) {
        require(depth <= 29);
        Table next;
        for (const auto &p : now) {
            const auto [q, a] = p.first;
            const int h = p.second;
            require(0 < q && q <= (~U(0)) / 1000 && a < q);
            std::cout << depth << ',' << digits(q) << ',' << digits(a) << ',' << h << '\n';
            ++total;
            if (h < 0) ++permanent;
            if (h > last) last = h;
            for (unsigned d = 0; d < 10; ++d) {
                const U b = d * q + a, r = 10 * q;
                const U g = gcd(b, r);
                const Point child{r / g, b / g};
                if (roots.count(child)) {
                    require(depth == 0);
                    continue;
                }
                const int k = lifetime(child.second, child.first, h);
                if (k < 0 || k > 37) require(next.emplace(child, k).second);
            }
        }
        now.swap(next);
    }
    require(total == 206150 && permanent == 132578 && last == 68);
}
