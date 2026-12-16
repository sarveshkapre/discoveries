// Search proper partial colorings of the block graph of a validated S(2,5,45).
// An uncolored word may displace its neighbors from a class; all classes stay legal.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Set = unsigned __int128;
using Design = std::array<Word,99>;

int size(Set x) { return std::popcount(Word(x)) + std::popcount(Word(x >> 64)); }
int first(Set x) { return Word(x) ? std::countr_zero(Word(x)) : 64 + std::countr_zero(Word(x >> 64)); }
Set member(int i) { return Set(1) << i; }
const Set all = member(99) - 1;

struct Coloring {
    std::array<Set,99> neighbors{};
    std::array<Set,13> classes{}, bestClasses{};
    std::array<std::array<int,13>,99> tabu{};
    Set missing = all;
    int colors, best = 0;
    std::mt19937 rng;
    Coloring(const Design &design, int k, unsigned seed) : colors(k), rng(seed) {
        for (int i = 0; i < 99; ++i) for (int j = 0; j < i; ++j)
            if (design[i] & design[j]) { neighbors[i] |= member(j); neighbors[j] |= member(i); }
    }
    unsigned pick(unsigned n) { return std::uniform_int_distribution<unsigned>(0,n-1)(rng); }
    void put(int i, int c, int step) {
        Set ejected = classes[c] & neighbors[i];
        missing = (missing & ~member(i)) | ejected;
        classes[c] = (classes[c] & ~ejected) | member(i);
        for (Set a = ejected; a; a &= a-1) tabu[first(a)][c] = step + 3 + pick(8) + size(missing)/2;
    }
    void search(int steps) {
        int last = 0;
        for (int step = 1; step <= steps; ++step) {
            int score = 99 - size(missing);
            if (score > best) { best = score; bestClasses = classes; last = step; }
            if (best >= 98) return;
            if (step - last > 1400) {
                classes = bestClasses; missing = all;
                for (auto group : classes) missing &= ~group;
                for (int j = 0; j < 6 && size(missing) > 1; ++j) put(first(missing), pick(colors), step);
                if (size(missing) <= 1) { best = 99-size(missing); bestClasses = classes; return; }
                last = step;
            }
            int minimum = 101, select = -1, destination = -1;
            unsigned ties = 0;
            for (Set todo = missing; todo; todo &= todo-1) {
                int i = first(todo);
                for (int c = 0; c < colors; ++c) {
                    int cost = size(classes[c] & neighbors[i]);
                    if (cost > minimum || (tabu[i][c] > step && score + 1 - cost <= best)) continue;
                    if (cost < minimum) { minimum = cost; ties = 0; }
                    if (pick(++ties) == 0) { select = i; destination = c; }
                }
            }
            if (select == -1) { select = first(missing); destination = pick(colors); }
            put(select, destination, step);
        }
        if (99-size(missing) > best) { best = 99-size(missing); bestClasses = classes; }
    }
};

void save(const Design &design, const Coloring &result, const std::string &file) {
    std::vector<Word> witness;
    for (int c = 0; c < result.colors; ++c) {
        for (Set group = result.bestClasses[c]; group; group &= group-1)
            witness.push_back(design[first(group)] | (Word(1) << (45+c)));
    }
    witness.push_back(Word(63) << 45);
    witness.push_back(Word(63) << 50);
    for (size_t i = 0; i < witness.size(); ++i) {
        if (std::popcount(witness[i]) != 6 || witness[i] >> (45+result.colors)) throw std::logic_error("invalid word");
        for (size_t j = 0; j < i; ++j)
            if (std::popcount(witness[i] & witness[j]) > 1) throw std::logic_error("invalid intersection");
    }
    std::ofstream out(file);
    out << "$BASE=16\n";
    for (auto w : witness) out << std::hex << w << '\n';
    if (!out) throw std::runtime_error("witness write failed");
}

int main(int argc, char **argv) {
    if (argc != 8) return 2;
    int start = std::stoi(argv[2]), end = std::stoi(argv[3]), colors = std::stoi(argv[4]), steps = std::stoi(argv[5]);
    unsigned seed = std::stoul(argv[6]);
    if (colors < 11 || colors > 13 || start < 1 || end < start || steps < 1) return 2;
    std::ifstream in(argv[1]);
    int best = 0;
    for (int n = 1; n <= end; ++n) {
        Design design{};
        for (auto &w : design) if (!(in >> std::hex >> w)) return 2;
        if (n < start) continue;
        Coloring color(design, colors, seed+n);
        color.search(steps);
        if (color.best > best) {
            best = color.best; save(design,color,argv[7]);
            std::cout << "design " << n << ", colored " << best << ", packing " << best+2 << std::endl;
        }
        if (best >= 98) return 0;
    }
}
