// Independently validate the six-exchange candidate file for the length-58 seed.
// Enumerate words in binary order and compare each directly with incumbent words.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Owners = std::pair<Mask, Mask>;

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    std::ifstream seed(argv[1]), table(argv[2]);
    std::string base;
    if (!(seed >> base) || base != "$BASE=16" || !table) return 2;
    std::vector<Mask> blocks;
    for (Mask w; seed >> std::hex >> w;) {
        if (w >> 58 || __builtin_popcountll(w) != 6) return 2;
        for (Mask previous : blocks) if (__builtin_popcountll(w & previous) > 1) return 2;
        blocks.push_back(w);
    }
    if (blocks.size() != 99 || !seed.eof()) return 2;
    std::unordered_map<Mask, Owners> expected;
    Mask w, low, high;
    while (table >> std::hex >> w >> low >> high) {
        if (!expected.emplace(w, Owners{low, high}).second) return 2;
    }
    if (!table.eof()) return 2;
    std::array<unsigned, 7> counts{};
    unsigned tested = 0;
    for (Mask word = 63; word < (Mask{1} << 58);) {
        ++tested;
        unsigned conflicts = 0;
        Owners owners{};
        bool incumbent = false;
        for (unsigned i = 0; i < blocks.size(); ++i) {
            if (word == blocks[i]) { incumbent = true; break; }
            Mask intersection = word & blocks[i];
            if ((intersection & (intersection - 1)) == 0) continue;
            if (++conflicts > 6) break;
            if (i < 64) owners.first |= Mask{1} << i;
            else owners.second |= Mask{1} << (i - 64);
        }
        if (!incumbent && conflicts <= 6) {
            auto entry = expected.find(word);
            if (entry == expected.end() || entry->second != owners) return 1;
            expected.erase(entry);
            ++counts[conflicts];
        }
        // Next larger integer with the same number of set bits.
        Mask bit = word & -word;
        Mask carry = word + bit;
        word = carry | (((carry ^ word) >> 2) / bit);
    }
    std::cout << "six-subsets checked " << tested << '\n';
    for (unsigned i = 0; i < counts.size(); ++i)
        std::cout << "conflicts " << i << ", candidates " << counts[i] << '\n';
    return tested == 40475358 && expected.empty() ? 0 : 1;
}
