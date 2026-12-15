// Prove bounds on the number of a design's pentads covered by 13 disjointness classes.
// Class sizes are at most nine. Test positive deviations above seven, then above six.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>

using Set = unsigned __int128;
using Word = std::uint64_t;
const Set allBlocks = (Set(1) << 99) - 1;
int count(Set s) { return std::popcount(Word(s)) + std::popcount(Word(s >> 64)); }
int first(Set s) { return Word(s) ? std::countr_zero(Word(s)) : 64 + std::countr_zero(Word(s >> 64)); }

struct Audit {
    std::array<Set,99> compatible{};
    std::vector<Set> sevens, large;
    int bestSevenBonus = 0, qualifyingFamilies = 0, survivors = 0;

    void enumerate(Set choices, Set chosen, int size) {
        if (size == 7) sevens.push_back(chosen);
        if (size > 7) large.push_back(chosen);
        while (choices && count(choices) + size >= 7) {
            int i = first(choices);
            Set bit = Set(1) << i;
            choices ^= bit;
            enumerate(choices & compatible[i], chosen | bit, size + 1);
        }
    }

    bool enoughSevens(const std::vector<Set> &classes, size_t start, Set used, int need) const {
        if (need <= 0) return true;
        for (size_t i = start; i + need <= classes.size(); ++i) {
            if (!(classes[i] & used) && enoughSevens(classes, i+1, used | classes[i], need-1)) return true;
        }
        return false;
    }

    void packLarge(size_t start, Set used, int number, int bonus) {
        bestSevenBonus = std::max(bestSevenBonus, bonus);
        if (bonus >= 7) {
            // With s sevens and at most (13-number-s) classes of size <=6,
            // the total is at most 78 + number + bonus + s.
            ++qualifyingFamilies;
            int need = 98 - 78 - number - bonus;
            std::vector<Set> available;
            for (Set row : sevens) if (!(row & used)) available.push_back(row);
            if (need <= 13-number && enoughSevens(available,0,0,need)) ++survivors;
        }
        if (number == 13) return;
        for (size_t i = start; i < large.size(); ++i) {
            int gain = count(large[i]) - 7;
            int possible = bonus + std::min(13-number,int(large.size()-i))*gain;
            if (possible < 7 && possible <= bestSevenBonus) break;
            if (!(large[i] & used)) packLarge(i+1,used | large[i],number+1,bonus+gain);
        }
    }

    explicit Audit(const std::array<Word,99> &blocks) {
        for (int i = 0; i < 99; ++i) for (int j = i+1; j < 99; ++j)
            if (!(blocks[i] & blocks[j])) compatible[i] |= Set(1) << j;
        enumerate(allBlocks,0,0);
        std::sort(large.begin(),large.end(),[](Set a,Set b){ return count(a) > count(b); });
        packLarge(0,0,0,0);
    }
};

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1]);
    std::array<Word,99> blocks{};
    int design = 0, totalSurvivors = 0;
    std::map<int,int> histogram;
    while (input >> std::hex >> blocks[0]) {
        for (int i = 1; i < 99; ++i) if (!(input >> std::hex >> blocks[i])) return 2;
        Audit a(blocks);
        ++design;
        ++histogram[a.bestSevenBonus];
        if (a.qualifyingFamilies) std::cout << "design " << design << ", large families " << a.qualifyingFamilies
            << ", survivors " << a.survivors << '\n';
        totalSurvivors += a.survivors;
    }
    for (auto [gain,frequency] : histogram) std::cout << "max bonus " << gain << ", designs " << frequency << '\n';
    std::cout << "designs " << design << ", surviving class families " << totalSurvivors << '\n';
    return input.eof() && design == 1072 ? 0 : 2;
}
