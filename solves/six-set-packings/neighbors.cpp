// Enumerate all candidate words that collide with at most k incumbent blocks.
// Each pair of coordinates has at most one owner, so the conflict set is exact.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
struct Conflicts {
    Word low = 0, high = 0;
    void add(int id) {
        if (id < 0) return;
        if (id < 64) low |= Word{1} << id;
        else high |= Word{1} << (id - 64);
    }
    int size() const { return __builtin_popcountll(low) + __builtin_popcountll(high); }
};

struct Neighborhood {
    int n, limit, owner[64][64];
    std::array<int,6> chosen;
    std::vector<Word> blocks;
    std::vector<std::uint64_t> histogram;
    Neighborhood(int points, int budget) : n(points), limit(budget), histogram(budget+1) {
        for (auto &row : owner) for (auto &id : row) id = -1;
    }
    void read(const char *name) {
        std::ifstream input(name);
        if (!input) throw std::runtime_error("Cannot read packing");
        std::string line;
        while (input >> line) {
            if (line == "$BASE=16") continue;
            auto w = std::stoull(line,nullptr,16);
            if ((w >> n) || __builtin_popcountll(w) != 6 || blocks.size() >= 128)
                throw std::runtime_error("Invalid block");
            for (int i=0;i<n;i++) if ((w>>i)&1)
                for (int j=0;j<i;j++) if ((w>>j)&1) {
                    if (owner[j][i] >= 0) throw std::runtime_error("Repeated pair");
                    owner[j][i]=blocks.size();
                }
            blocks.push_back(w);
        }
    }
    void generate(int first, int depth, Word w, Conflicts cost) {
        if (depth == 6) {
            if (cost.size()==1) {
                int id = cost.low ? __builtin_ctzll(cost.low) : 64+__builtin_ctzll(cost.high);
                if (blocks[id]==w) return;
            }
            histogram[cost.size()]++;
            std::cout << std::hex << w << ' ' << cost.low << ' ' << cost.high << '\n';
            return;
        }
        for (int i=first;i<=n-(6-depth);i++) {
            auto next=cost;
            for (int j=0;j<depth;j++) next.add(owner[chosen[j]][i]);
            if (next.size()>limit) continue;
            chosen[depth]=i;
            generate(i+1, depth+1, w|(Word{1}<<i),next);
        }
    }
};

int main(int argc, char **argv) {
    if (argc!=4) return 2;
    int n=std::stoi(argv[1]), limit=std::stoi(argv[2]);
    if (n<6 || n>=64 || limit<0 || limit>15) return 2;
    Neighborhood search(n,limit);
    search.read(argv[3]);
    search.generate(0,0,0,{});
    for (int i=0;i<=limit;i++)
        std::cerr << "conflicts=" << i << " candidates=" << search.histogram[i] << '\n';
}
