// Count exact contingency-table histograms for the 24 four-label permutations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

int main() {
    using Permutation = std::array<int, 4>;
    using Histogram = std::array<int, 5>;  // smaller route size, then four frequency classes
    Permutation permutation{0, 1, 2, 3};
    std::vector<Permutation> permutations;
    do {
        permutations.push_back(permutation);
    } while (std::next_permutation(permutation.begin(), permutation.end()));

    std::map<Histogram, std::pair<int, std::uint32_t>> totals;
    constexpr std::uint32_t full_mask = (1u << 24) - 1;
    std::array<int, 16> cell_counts{};
    std::uint32_t mask = 0;
    int size = 0;
    // Setting the final bit to zero counts each complementary pair exactly once.
    for (std::uint32_t step = 0; step < (1u << 23); ++step) {
        if (step != 0) {
            int index = __builtin_ctz(step);
            mask ^= 1u << index;
            int delta = (mask & (1u << index)) ? 1 : -1;
            size += delta;
            for (int query = 0; query < 4; ++query)
                cell_counts[4 * query + permutations[index][query]] += delta;
        }
        Histogram key{};
        key[0] = std::min(size, 24 - size);
        for (auto count : cell_counts)
            ++key[1 + std::min(count, 6 - count)];
        auto &entry = totals[key];
        if (entry.first == 0)
            entry.second = size > 12 ? full_mask ^ mask : mask;
        ++entry.first;
    }
    for (const auto &[key, entry] : totals) {
        for (auto v : key) std::cout << v << ' ';
        std::cout << entry.first << ' ' << entry.second << '\n';
    }
}
