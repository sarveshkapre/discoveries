// A separate, variable-resolution check for t = 0,...,37.
// Use --cells for one line of output per final cell instead of progress.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Index = std::uint64_t;
using Mask = std::unordered_set<Index>;

static void require(bool ok) {
    if (!ok) throw std::runtime_error("check failed");
}

static bool has_both_neighbors(Index v, Index n, const Mask &live) {
    // Decimal rotation is multiplication by ten on the circle.
    const Index lo = (10 * v) % n;
    bool outgoing = false;
    for (Index j = 0; j < 10; ++j) {
        if (live.count(lo + j)) {
            outgoing = true;
            break;
        }
    }
    if (!outgoing) return false;
    for (Index k = 0; k < 10; ++k)
        if (live.count((k * n + v) / 10)) return true;
    return false;
}

static Index successor(Index v, Index n, const Mask &live) {
    const Index lo = (10 * v) % n;
    Index result = n;
    for (Index j = 0; j < 10; ++j) {
        if (live.count(lo + j)) {
            require(result == n);
            result = lo + j;
        }
    }
    require(result != n);
    return result;
}

int main(int argc, char **argv) {
    const bool cells = argc == 2 && std::string(argv[1]) == "--cells";
    require(cells || argc == 1);
    Index n = 100;
    std::vector<Index> grid;
    for (Index v = 0; v < n; ++v)
        if (v % 11) grid.push_back(v);
    if (!cells) std::cout << "t grid_size initial retained scans\n";
    for (int t = 0; t <= 37; ++t) {
        require(n == (Index(100) << t));
        const auto initial = grid.size();
        Mask live(grid.begin(), grid.end());
        int scans = 0;
        while (true) {
            ++scans;
            std::size_t end = 0;
            for (const auto v : grid) {
                if (has_both_neighbors(v, n, live)) grid[end++] = v;
                else live.erase(v);
            }
            if (end == grid.size()) break;
            grid.resize(end);
        }
        require(live.size() == grid.size());
        if (!cells) std::cout << t << ' ' << n << ' ' << initial << ' '
                              << grid.size() << ' ' << scans << '\n';
        if (t == 37) {
            require(grid.size() == 1048);
            std::map<int, int> periods;
            for (const auto v : grid) {
                int length = 0;
                auto x = v;
                do {
                    x = successor(x, n, live);
                    ++length;
                    require(length <= 1048);
                } while (x != v);
                ++periods[length];
                if (cells) std::cout << v << '\n';
            }
            if (!cells) {
                std::cout << "period counts\n";
                for (const auto &p : periods) std::cout << p.first << ' ' << p.second << '\n';
            }
            return 0;
        }
        // Child z has the parent z/2. Doubling sends it to cell z mod n
        // on the same old grid. Both must have passed the t-layer test.
        std::vector<Index> next;
        for (const auto v : grid)
            for (Index z = 2 * v; z <= 2 * v + 1; ++z)
                if (live.count(z % n)) next.push_back(z);
        grid.swap(next);
        n *= 2;
    }
    return 1;
}
