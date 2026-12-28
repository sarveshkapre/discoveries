// An independent finite check for MO 508858. No symmetry reduction.
// c++ -std=c++17 -O3 independent.cpp -o independent && ./independent
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Point = std::array<int, 3>;
using Joint = std::array<int, 4>; // three integer numerators, common denominator
using Mask = std::uint32_t;
using Key = std::pair<int, int>;  // number of segments and excess visits

static int size(Mask x) {
    int n = 0;
    while (x) {
        ++n;
        x &= x - 1;
    }
    return n;
}

static Point difference(Point a, Point b) {
    for (int i = 0; i < 3; ++i) a[i] -= b[i];
    return a;
}

static Point offset(Point a, Point d, int t) {
    for (int i = 0; i < 3; ++i) a[i] += d[i] * t;
    return a;
}

static bool grid(Point a) {
    for (int x : a) if (x < 0 || x > 2) return false;
    return true;
}

static Mask pointBit(Point a) {
    return Mask{1} << (9 * a[0] + 3 * a[1] + a[2]);
}

struct Arc {
    Mask hit;
    int count;
    std::vector<int> next;
};

static std::vector<Arc> arcs;
static std::map<Joint, std::vector<int>> initial, terminal;

static void endpoints(std::map<Joint, std::vector<int>>& index, int id, Point a, Point d) {
    // A nonparallel intersection comes from two equations with coefficients
    // and right hand sides of magnitude <= 2. Both determinants are <= 8.
    // When two collinear arcs share just the middle hit, a turn between
    // them can only be at that hit, parameter zero.
    for (int q = 1; q <= 8; ++q) for (int p = 0; p <= 8; ++p) {
        if (std::gcd(p, q) != 1) continue;
        if (p >= q && grid(offset(a, d, 1))) continue;
        Joint w{0, 0, 0, q};
        for (int i = 0; i < 3; ++i) w[i] = q * a[i] + p * d[i];
        index[w].push_back(id);
    }
}

static void build() {
    // Primitive lattice steps. Generate every list of at least two hits.
    for (int i = 0; i < 27; ++i) {
        Point a{i / 9, i / 3 % 3, i % 3};
        for (int j = 0; j < 27; ++j) {
            Point b{j / 9, j / 3 % 3, j % 3};
            Point d = difference(b, a);
            if (std::gcd(d[0], std::gcd(d[1], d[2])) != 1) continue;
            Mask m = pointBit(a);
            for (Point end = b; grid(end); end = offset(end, d, 1)) {
                m |= pointBit(end);
                int id = static_cast<int>(arcs.size());
                arcs.push_back({m, size(m), {}});
                endpoints(initial, id, a, difference(a, b));
                endpoints(terminal, id, end, d);
            }
        }
    }
    int free = 0, shared = 0;
    for (auto const& [point, left] : terminal) {
        auto it = initial.find(point);
        if (it == initial.end()) continue;
        for (int i : left) for (int j : it->second) {
            int common = size(arcs[i].hit & arcs[j].hit);
            if (common > 1) continue;
            arcs[i].next.push_back(j);
            if (common) ++shared;
            else ++free;
            if (!common && arcs[i].count == 3 && arcs[j].count == 3)
                throw std::logic_error("two disjoint adjacent triples");
        }
    }
    std::cout << arcs.size() << " arcs, " << free << " exterior and "
              << shared << " shared transitions\n";
}

static void disjointPaths(int i, Mask used) {
    for (int j : arcs[i].next) {
        auto const& a = arcs[j];
        if (used & a.hit) continue;
        if (a.count == 3) throw std::logic_error("disjoint bridge");
        disjointPaths(j, used | a.hit);
    }
}

static std::map<Key, std::set<Mask>> runs;
static std::uint64_t explored = 0;

static void walk(int i, Mask used, int length, int visits, int cost) {
    ++explored;
    auto const& a = arcs[i];
    int gain = visits - 2 * length - 1;
    if (size(used) == 2 * length + 1 && cost + (a.count == 2) <= 4) {
        if (cost + (a.count == 2) != length - 1 - 2 * gain)
            throw std::logic_error("inconsistent accounting");
        // A single run needs length 13. Multiple runs each cost at most 2.
        if (length == 13 || length - 1 - 2 * gain <= 2)
            runs[{length, gain}].insert(used);
    }
    if (length == 13) return;
    for (int j : a.next) {
        auto const& b = arcs[j];
        bool shared = (a.hit & b.hit) != 0;
        int price = (a.count == b.count) +
                    2 * (shared && (a.count != 3 || b.count != 3));
        if (cost + price > 4) continue;
        Mask m = used | b.hit;
        // The remaining suffix covers at most twice its length plus one.
        if (size(m) < 2 * (length + 1)) continue;
        walk(j, m, length + 1, visits + b.count - shared, cost + price);
    }
}

static void combine(int parts, int length, int need, int budget, Mask used) {
    if (!parts) {
        if (length == 0 && need <= 0)
            throw std::logic_error("a family attained the forbidden bound");
        return;
    }
    for (auto const& [key, masks] : runs) {
        auto [k, g] = key;
        int price = k - 1 - 2 * g;
        if (price > budget || k + parts - 1 > length) continue;
        if (parts == 1 && (length != k || need > g)) continue;
        for (Mask m : masks) if (!(used & m))
            combine(parts - 1, length - k, need - g, budget - price, used | m);
    }
}

int main(int argc, char**) {
    build();
    for (int i = 0; i < static_cast<int>(arcs.size()); ++i)
        if (arcs[i].count == 3) disjointPaths(i, arcs[i].hit);
    for (int i = 0; i < static_cast<int>(arcs.size()); ++i) {
        auto const& a = arcs[i];
        walk(i, a.hit, 1, a.count, a.count == 2);
    }
    std::cout << explored << " prefixes\n";
    for (auto const& [key, masks] : runs)
        std::cout << key.first << ' ' << key.second << ' ' << masks.size() << '\n';
    for (int c = 0; c <= 2; ++c) combine(c + 1, 13 - c, 4, 4 - 2*c, 0);
    std::cout << "No family can attain 31 visits.\n";
    if (argc > 1)
        for (auto const& [key, masks] : runs)
            for (Mask m : masks)
                std::cout << "mask " << key.first << ' ' << key.second << ' ' << m << '\n';
}
