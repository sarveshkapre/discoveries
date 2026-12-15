// Enumerate point sets in PG(2,11) stable under (x,y) -> (3x,3y).
// For each selection of five-point orbits, optimize the points at infinity exactly.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Line = std::vector<int>;
constexpr int q = 11, directions = 12;
int mod(int x) { return (x%q + q)%q; }
int contribution(int points) { return (points >= 6) + (points >= 11); }

struct Plane {
    std::array<std::array<Line,11>,12> affine;
    std::array<std::array<int,5>,24> orbits{};
    // Representatives of the intercept orbits are 0, 1, and 2 (a nonsquare).
    std::array<std::array<int,36>,24> increment{};
    std::array<int,36> occupancy{};
    std::array<int,3> best{};
    std::array<std::uint64_t,12> examined{};
    std::string outPrefix;

    explicit Plane(std::string out) : outPrefix(std::move(out)) {
        for (int x=0;x<q;++x) for (int y=0;y<q;++y) for (int d=0;d<directions;++d) {
            int intercept = d == q ? x : mod(y-d*x);
            affine[d][intercept].push_back(q*x+y);
        }
        for (int d=0;d<directions;++d) for (int side=0;side<2;++side) {
            int o=2*d+side, a=side+1;
            for (int t=0;t<5;++t,a=mod(3*a)) {
                int x = d == q ? 0 : a, y = d == q ? a : mod(d*a);
                orbits[o][t] = q*x+y;
                for (int slope=0;slope<directions;++slope) {
                    int b = slope == q ? x : mod(y-slope*x);
                    if (b < 3) ++increment[o][3*slope+b];
                }
            }
        }
    }

    void record(int n, int score, unsigned selected, int center, const std::array<int,12> &axis, int usedAxis) {
        std::array<bool,133> chosen{};
        for (int o=0;o<24;++o) if (selected>>o & 1) for (int p : orbits[o]) chosen[p]=true;
        chosen[0]=center;
        for (int i=0;i<usedAxis;++i) chosen[121+axis[i]]=true;
        std::array<int,133> label{};
        int points=0;
        for (int p=0;p<133;++p) if (chosen[p]) label[p]=points++;
        if (points!=n) throw std::logic_error("wrong point count");
        std::vector<Word> words;
        auto addLine = [&](const Line &line) {
            std::vector<int> active;
            for (int p : line) if (chosen[p]) active.push_back(label[p]);
            auto add = [&](size_t start) {
                Word w=0; for (size_t j=start;j<start+6;++j) w |= Word(1)<<active[j];
                words.push_back(w);
            };
            if (active.size()>=6) add(0);
            if (active.size()>=11) add(active.size()-6);
        };
        for (int d=0;d<directions;++d) for (Line line : affine[d]) {
            line.push_back(121+d); addLine(line);
        }
        Line infinity(12); std::iota(infinity.begin(),infinity.end(),121); addLine(infinity);
        if (int(words.size())!=score) throw std::logic_error("orbit score disagrees with all 133 lines");
        for (size_t i=0;i<words.size();++i) for (size_t j=0;j<i;++j)
            if (std::popcount(words[i]&words[j])>1) throw std::logic_error("repeated pair");
        std::ofstream out(outPrefix + std::to_string(n) + ".txt");
        out << "$BASE=16\n"; for (Word w:words) out << std::hex << w << '\n';
        if (!out) throw std::runtime_error("witness write failed");
        best[n-56]=score;
    }

    void evaluate(unsigned selected, int m) {
        ++examined[m];
        for (int center=0;center<2;++center) {
            std::array<int,12> gain{}, axis{};
            int total=0;
            for (int d=0;d<directions;++d) {
                int low = occupancy[3*d]+center, mid=occupancy[3*d+1], high=occupancy[3*d+2];
                int base = contribution(low)+5*(contribution(mid)+contribution(high));
                total += base;
                gain[d]=contribution(low+1)+5*(contribution(mid+1)+contribution(high+1))-base;
            }
            std::iota(axis.begin(),axis.end(),0);
            std::sort(axis.begin(),axis.end(),[&](int i,int j){return gain[i]>gain[j];});
            int added=0;
            for (int used=0;used<=12;++used) {
                int n=5*m+center+used;
                if (56<=n && n<=58) {
                    int score=total+added+contribution(used);
                    if (score>best[n-56]) record(n,score,selected,center,axis,used);
                }
                if (used<12) added += gain[axis[used]];
            }
        }
    }

    void run(int start=0, int size=0, unsigned selected=0) {
        if (size>=9) evaluate(selected,size);
        if (size==11) return;
        for (int o=start;o<24 && size+24-o>=9;++o) {
            for (int i=0;i<36;++i) occupancy[i]+=increment[o][i];
            run(o+1,size+1,selected | (1u<<o));
            for (int i=0;i<36;++i) occupancy[i]-=increment[o][i];
        }
    }
};

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    Plane p(argv[1]); p.run();
    for (int m=9;m<=11;++m) std::cout << m << " orbits, subsets " << p.examined[m] << '\n';
    for (int n=56;n<=58;++n) std::cout << "length " << n << ", optimum " << p.best[n-56] << '\n';
}
