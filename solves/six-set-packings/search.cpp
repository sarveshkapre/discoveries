// Look for a 100-block packing by repairing repeated pairs in 100 six-sets.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Block = std::array<int,6>;

struct Search {
    int n, count[64][64]{}, conflicts=0, best=2000;
    std::vector<Block> blocks, bestBlocks;
    std::mt19937 rng;
    Search(int size, unsigned seed) : n(size), rng(seed) {}

    int pick(int nchoices) { return std::uniform_int_distribution<int>(0,nchoices-1)(rng); }

    void pair(int x,int y,int delta) {
        int old=count[x][y];
        conflicts += std::max(0,old+delta-1)-std::max(0,old-1);
        count[x][y]=count[y][x]=old+delta;
    }

    void add(Block b) {
        for (int i=0;i<6;i++)
            for (int j=0;j<i;j++) pair(b[i],b[j],1);
        blocks.push_back(b);
    }

    void replace(int b,int j,int y) {
        int x=blocks[b][j];
        for (int i=0;i<6;i++) if (i!=j) {
            int z=blocks[b][i];
            pair(x,z,-1);
            pair(y,z,1);
        }
        blocks[b][j]=y;
    }

    void load(const char *file) {
        std::ifstream data(file);
        if (!data) throw std::runtime_error("Missing seed");
        std::string s;
        while (data>>s) {
            if (s=="$BASE=16") continue;
            Word w=std::stoull(s,nullptr,16);
            if (std::popcount(w)!=6 || w>>n) throw std::runtime_error("Invalid word");
            Block b{};
            for (int &x:b) {x=std::countr_zero(w); w&=w-1;}
            add(b);
        }
        if (conflicts || blocks.size()>100 || blocks.empty()) throw std::runtime_error("Invalid packing");
        while (blocks.size()<100) {
            Block b{};
            for (int j=0;j<6;j++){
                int x;
                do { x=pick(n); } while(std::find(b.begin(),b.begin()+j,x)!=b.begin()+j);
                b[j]=x;
            }
            add(b);
        }
    }

    void walk(int iterations,const char *result) {
        int tabu[100][64]{}, lastBest=0;
        for(int step=1;step<=iterations;step++) {
            if (conflicts<best) {best=conflicts;bestBlocks=blocks;lastBest=step;}
            if (!conflicts) {
                std::ofstream out(result);
                out << "$BASE=16\n";
                for (const auto &b:blocks) {
                    Word w=0;
                    for(int x:b) w|=Word{1}<<x;
                    out<<std::hex<<w<<'\n';
                }
                return;
            }
            if (step-lastBest>14000) {
                blocks.clear();
                for(auto &r:count) std::fill(r,r+64,0);
                conflicts=0;
                for(auto b:bestBlocks) add(b);
                for (auto &r:tabu) std::fill(r,r+64,0);
                for(int k=0, kicks=5+pick(16);k<kicks;k++) {
                    int b=pick(100), j=pick(6), y;
                    do {y=pick(n);} while (std::find(blocks[b].begin(),blocks[b].end(),y)!=blocks[b].end());
                    replace(b,j,y);
                }
                lastBest=step;
            }
            // Examine every point in a repeated pair. Score all legal replacements by
            // the exact change in excess multiplicity; use tabu tenure to escape ties.
            int bn=-1,jn=0,yn=0,small=1000,ties=0;
            for(int b=0;b<100;b++){
                Word used=0;
                for(int x:blocks[b]) used|=Word{1}<<x;
                for(int j=0;j<6;j++){
                    int x=blocks[b][j], freed=0;
                    for(int z:blocks[b]) freed+=count[x][z]>=2;
                    if (!freed) continue;
                    Word allowed=((Word{1}<<n)-1)^used;
                    while(allowed){
                        int y=std::countr_zero(allowed); allowed&=allowed-1;
                        int score=-freed;
                        for (int z:blocks[b]) if(z!=x) score+=count[y][z]>0;
                        if(tabu[b][y]>step && conflicts+score>=best) continue;
                        if(score<small){small=score;ties=0;}
                        if(score==small && pick(++ties)==0){bn=b;jn=j;yn=y;}
                    }
                }
            }
            if(bn<0) {for(auto &r:tabu) std::fill(r,r+64,0);continue;}
            tabu[bn][blocks[bn][jn]]=step+9+pick(22);
            replace(bn,jn,yn);
        }
        std::cout<<"best excess="<<best<<'\n';
    }
};

int main(int argc,char **argv) {
    if(argc!=6) return 2;
    int n=std::stoi(argv[1]);
    if(n<7 || n>=64) return 2;
    Search search(n,std::stoul(argv[3]));
    search.load(argv[2]);
    search.walk(std::stoi(argv[4]),argv[5]);
}
