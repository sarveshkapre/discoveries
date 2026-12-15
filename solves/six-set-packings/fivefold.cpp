// Construct a length-58, size-100 packing with a prescribed point permutation:
// eleven 5-cycles and three fixed points. Develop 20 six-sets under this action.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Block = std::array<int, 6>;
using Family = std::array<Block, 20>;
using Mask = std::uint64_t;

int translate(int x, int offset) {
    return x >= 55 ? x : x - x % 5 + (x % 5 + offset) % 5;
}

struct Search {
    // Each unordered pair is identified with the least pair in its orbit.
    int orbit[58][58]{};
    std::array<int, 58 * 58> frequency{};
    Family family{}, bestFamily{};
    std::mt19937 rng;
    int overlap = 0, best = 301, mixedPerPoint;

    Search(unsigned seed, int mixed) : rng(seed), mixedPerPoint(mixed) {
        for (int x = 0; x < 58; ++x) for (int y = x + 1; y < 58; ++y) {
            int key = 58 * 58;
            for (int t = 0; t < 5; ++t) {
                auto a = translate(x, t), b = translate(y, t);
                key = std::min(key, std::min(a,b) * 58 + std::max(a,b));
            }
            orbit[x][y] = orbit[y][x] = key;
        }
    }

    int pick(int n) { return std::uniform_int_distribution<int>(0, n - 1)(rng); }

    void update(int key, int delta) {
        int &f = frequency[key];
        overlap += std::max(0, f + delta - 1) - std::max(0, f - 1);
        f += delta;
    }

    void restore(Family start) {
        family = start;
        frequency.fill(0);
        overlap = 0;
        for (const auto &row : family)
            for (int i = 0; i < 6; ++i) for (int j = 0; j < i; ++j)
                update(orbit[row[i]][row[j]], 1);
    }

    void initialize() {
        Family start{};
        for (int r = 0; r < 20; ++r) {
            auto &row = start[r];
            for (int j = 0; j < 6; ++j) {
                int x;
                if (j == 5 && r < 3 * mixedPerPoint) x = 55 + r % 3;
                else do { x = pick(55); } while (std::find(row.begin(), row.begin()+j, x) != row.begin()+j);
                row[j] = x;
            }
        }
        restore(start);
    }

    void move(bool kick) {
        int r, j;
        for (;;) {
            r = pick(20); j = pick(6);
            auto &row = family[r];
            if (row[j] >= 55) continue;
            bool bad = false;
            for (int i = 0; i < 6; ++i) if (i != j && frequency[orbit[row[j]][row[i]]] > 1) bad = true;
            if (bad || kick) break;
        }
        auto &row = family[r];
        int old = row[j];
        for (int i = 0; i < 6; ++i) if (i != j) update(orbit[old][row[i]], -1);
        int minLoss = 6, ties = 0, selected = old;
        for (int x = 0; x < 55; ++x) {
            if (std::find(row.begin(), row.end(), x) != row.end()) continue;
            int loss = 0;
            for (int i = 0; i < 6; ++i) if (i != j) {
                int &f = frequency[orbit[x][row[i]]];
                if (f++ > 0) ++loss;
            }
            for (int i = 0; i < 6; ++i) if (i != j) --frequency[orbit[x][row[i]]];
            if (kick) loss = 0;
            if (loss < minLoss) { minLoss = loss; ties = 0; }
            if (loss == minLoss && pick(++ties) == 0) selected = x;
        }
        row[j] = selected;
        for (int i = 0; i < 6; ++i) if (i != j) update(orbit[selected][row[i]], 1);
    }

    int directExcess(const Family &rows, std::vector<Mask> &words) const {
        std::array<std::array<int,58>,58> repeated{};
        int excess = 0;
        for (const auto &row : rows) for (int t = 0; t < 5; ++t) {
            Mask w = 0;
            for (auto x : row) w |= Mask{1} << translate(x,t);
            if (std::popcount(w) != 6) throw std::logic_error("wrong weight");
            words.push_back(w);
            for (int i = 0; i < 6; ++i) for (int j = 0; j < i; ++j) {
                int x = translate(row[i],t), y = translate(row[j],t);
                if (repeated[std::min(x,y)][std::max(x,y)]++ > 0) ++excess;
            }
        }
        return excess;
    }

    void run(int budget, const char *destination) {
        initialize();
        int last = 0;
        for (int step = 0; step <= budget; ++step) {
            if (overlap < best) { best = overlap; bestFamily = family; last = step; }
            if (!best || step == budget) break;
            if (step-last > 5000) {
                restore(bestFamily);
                for (int i = 0; i < 5; ++i) move(true);
                last = step;
            } else move(pick(100) == 0);
        }
        std::vector<Mask> words;
        int excess = directExcess(bestFamily, words);
        if (excess != best*5 || words.size() != 100) throw std::logic_error("score mismatch");
        std::cout << "best excess pair orbits " << best << ", direct excess " << excess << '\n';
        if (best == 0) {
            if (std::set<Mask>(words.begin(),words.end()).size()!=100) throw std::logic_error("duplicate words");
            std::ofstream out(destination);
            out << "$BASE=16\n";
            for (auto w : words) out << std::hex << w << '\n';
            if (!out) throw std::runtime_error("failed to write witness");
        }
    }
};

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    unsigned seed = std::stoul(argv[1]);
    int steps = std::stoi(argv[2]), mixed = std::stoi(argv[3]);
    if (steps < 0 || mixed < 0 || mixed > 2) return 2;
    Search(seed, mixed).run(steps, argv[4]);
}
