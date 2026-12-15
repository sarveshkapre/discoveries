// Complete eleven prescribed short-orbit blocks by fifteen length-six block orbits.
// Each residual pair orbit has six elements. Covering it once suffices for all six.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <stdexcept>
#include <vector>

using Block = std::array<int,6>;
using Word = std::uint64_t;
using Counts = std::array<int,300>;

int shiftPoint(int x,int k) {
    return x<54 ? 6*(x/6)+(x+k)%6 : 54+(x+k)%3;
}
int groupOf(int x) { return x<36 ? 6*(x/12)+x%6 : 18+x%3; }

struct Search {
    int orbit[57][57], sizes[300]{}, number=0;
    Counts baseline{}, used{};
    std::vector<Word> shortBlocks;
    std::array<Block,15> rows{}, bestRows{};
    int best=10000;
    std::mt19937 random;
    explicit Search(unsigned seed) : random(seed) {
        for (auto &r:orbit) std::fill(r,r+57,-1);
        for (int x=0;x<57;++x) for (int y=0;y<x;++y) {
            if (groupOf(x)==groupOf(y) || orbit[x][y]!=-1) continue;
            for (int k=0;k<6;++k) {
                int a=shiftPoint(x,k),b=shiftPoint(y,k);
                if (orbit[a][b]==-1) ++sizes[number];
                orbit[a][b]=orbit[b][a]=number;
            }
            ++number;
        }
        if (number!=256) throw std::runtime_error("wrong number of pair orbits");
    }

    int pick(int n) { return std::uniform_int_distribution<int>(0,n-1)(random); }

    void setSkeleton(std::istream &in) {
        std::set<std::pair<int,int>> pairs;
        for (int i=0;i<11;++i) {
            Word w;
            if (!(in>>std::hex>>w) || std::popcount(w)!=6 || w>>57)
                throw std::runtime_error("invalid skeleton row");
            shortBlocks.push_back(w);
            for (int x=0;x<57;++x) if (w>>x&1)
                for (int y=0;y<x;++y) if (w>>y&1) {
                    int id=orbit[x][y];
                    if (id<0 || !pairs.emplace(x,y).second) throw std::runtime_error("bad skeleton pair");
                    ++baseline[id];
                }
        }
        int remaining=0;
        for (int i=0;i<number;++i) {
            if (baseline[i] && baseline[i]!=sizes[i]) throw std::runtime_error("incomplete orbit");
            baseline[i]=baseline[i]!=0;
            if (!baseline[i]) {
                if (sizes[i]!=6) throw std::runtime_error("short pair remaining");
                ++remaining;
            }
        }
        if (remaining!=225) throw std::runtime_error("wrong number of residual pairs");
    }

    bool valid(const Block &row) const {
        std::array<bool,300> seen{};
        for (int i=0;i<6;++i) for (int j=0;j<i;++j) {
            int id=orbit[row[i]][row[j]];
            if (id<0 || sizes[id]!=6 || seen[id]) return false;
            seen[id]=true;
        }
        return true;
    }

    void randomRow(int r) {
        do {
            for (int j=0;j<6;++j) rows[r][j]=(r<4 && j==0)?54+pick(3):pick(54);
        } while (!valid(rows[r]));
    }

    int recount() {
        used=baseline;
        for (auto row:rows)
            for (int i=0;i<6;++i) for (int j=0;j<i;++j) ++used[orbit[row[i]][row[j]]];
        int excess=0;
        for (int i=0;i<number;++i) excess+=std::max(0,used[i]-1);
        return excess;
    }

    void save(const char *file,int score) const {
        std::set<Word> words(shortBlocks.begin(),shortBlocks.end());
        for (const auto &row:rows) for (int k=0;k<6;++k) {
            Word w=0;
            for (int x:row) w|=Word(1)<<shiftPoint(x,k);
            words.insert(w);
        }
        int counts[57][57]{},excess=0;
        if (words.size()!=101) throw std::runtime_error("duplicate expanded block");
        for (Word w:words) {
            if (std::popcount(w)!=6) throw std::runtime_error("wrong weight");
            for (int x=0;x<57;++x) if (w>>x&1)
                for (int y=0;y<x;++y) if (w>>y&1) {
                    if (groupOf(x)==groupOf(y)) throw std::runtime_error("same group");
                    excess+=(++counts[x][y]>1);
                }
        }
        if (excess!=6*score) throw std::runtime_error("inconsistent expansion");
        std::ofstream out(file);
        out << "$BASE=16\n";
        for (Word w:words) out<<std::hex<<w<<'\n';
        if (!out) throw std::runtime_error("write failed");
    }

    int solve(int steps,const char *file,int &global) {
        for (int r=0;r<15;++r) randomRow(r);
        int score=recount(), last=0;
        int tabu[15][57]{};
        for (int step=1;step<=steps;++step) {
            if (score<best) {
                best=score; bestRows=rows; last=step;
                if (best<global) { global=best; save(file,best); }
            }
            if (!score) return best;
            if (step-last>1200) {
                rows=bestRows;
                for (int k=0;k<2;++k) randomRow(pick(15));
                score=recount(); last=step;
            }
            int br=-1,bj=-1,by=-1,delta=16,ties=0;
            for (int r=0;r<15;++r) for (int j=0;j<6;++j) {
                const auto &row=rows[r];
                int x=row[j], released=0;
                std::array<bool,300> old{}, retained{};
                for (int u=0;u<6;++u) if (u!=j) {
                    int id=orbit[x][row[u]];
                    old[id]=true;
                    released+=used[id]>1;
                }
                if (!released) continue;
                for (int u=0;u<6;++u) if (u!=j)
                    for (int v=0;v<u;++v) if (v!=j) retained[orbit[row[u]][row[v]]]=true;
                bool shortSlot=(r<4 && j==0);
                for (int y=shortSlot?54:0;y<(shortSlot?57:54);++y) if (y!=x) {
                    int cost=-released;
                    std::array<int,5> fresh{};
                    int n=0;
                    for (int u=0;u<6;++u) if (u!=j) {
                        int id=orbit[y][row[u]];
                        if (id<0 || sizes[id]!=6 || retained[id] ||
                            std::find(fresh.begin(),fresh.begin()+n,id)!=fresh.begin()+n) break;
                        fresh[n++]=id;
                        cost+=used[id]-int(old[id])>0;
                    }
                    if (n!=5 || cost>delta || (tabu[r][y]>step && score+cost>=best)) continue;
                    if (cost<delta) {delta=cost;ties=0;}
                    if (pick(++ties)==0) {br=r;bj=j;by=y;}
                }
            }
            if (br<0) {randomRow(pick(15));score=recount();continue;}
            int x=rows[br][bj];
            for (int u=0;u<6;++u) if (u!=bj) {
                --used[orbit[x][rows[br][u]]];
                ++used[orbit[by][rows[br][u]]];
            }
            tabu[br][x]=step+5+pick(9);
            rows[br][bj]=by;
            score+=delta;
        }
        if (score<best) {best=score;if (best<global){global=best;save(file,best);}}
        return best;
    }
};

int main(int argc,char **argv) {
    if (argc!=6) return 2;
    std::ifstream in(argv[1]);
    int count=std::stoi(argv[2]), steps=std::stoi(argv[3]), global=10000;
    unsigned seed=std::stoul(argv[4]);
    for (int n=0;n<count;++n) {
        Search s(seed+n);
        s.setSkeleton(in);
        int best=s.solve(steps,argv[5],global);
        std::cout<<"skeleton "<<n+1<<" excess pair orbits "<<best<<" best "<<global<<std::endl;
        if (best==0) return 0;
    }
}
