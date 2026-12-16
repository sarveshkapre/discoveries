// Lift a layer matrix through the order-two character of the cyclic symmetry.
// A point of phase p contributes (-1)^p to its layer. A whole row may change
// sign independently, by translating its representative by three steps.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using Column=std::array<std::int8_t,15>;
using Gram=std::array<std::array<int,9>,9>;
using Options=std::array<std::vector<int>,9>;

struct SignedColumn {
    Column entry{};
    unsigned negative=0, support=0;
};
struct Factor {
    std::array<std::array<int,10>,15> counts{};
    std::array<std::vector<SignedColumn>,9> candidates;
    std::array<SignedColumn,9> selected{};
    Gram target{};
    int matrixId, limit, solutionLimit, nodes=0, solutions=0;
    bool capped=false;
    std::ostream &out;
    Factor(int i,int budget,int samples,std::ostream &dest):matrixId(i),limit(budget),solutionLimit(samples),out(dest){}
    void enumerate(int c,int r,int square,SignedColumn &v) {
        if(square>target[c][c])return;
        if(r==15){
            if(square==target[c][c]){
                v.support=v.negative=0;
                for(int i=0;i<15;++i){
                    if(v.entry[i])v.support|=1u<<i;
                    if(v.entry[i]<0)v.negative|=1u<<i;
                }
                candidates[c].push_back(v);
            }
            return;
        }
        int a=counts[r][c];
        if(a<0||a>2)throw std::logic_error("unsupported layer multiplicity");
        for(int v0=-a;v0<=a;v0+=2) {
            v.entry[r]=v0;
            enumerate(c,r+1,square+v0*v0,v);
        }
    }
    bool matches(const Column &a,const Column &b,int value)const {
        int dot=0;for(int r=0;r<15;++r)dot+=int(a[r])*b[r];
        return dot==value;
    }
    void dfs(int columns,unsigned occupied,const Options &options){
        if(capped || solutions>=solutionLimit)return;
        if(++nodes>limit){capped=true;return;}
        if(columns==511){
            ++solutions;
            out<<matrixId;
            for(int r=0;r<15;++r)for(int c=0;c<9;++c)out<<' '<<int(selected[c].entry[r]);
            out<<'\n';return;
        }
        int chosen=-1,best=100000;
        for(int c=0;c<9;++c)if(!(columns>>c&1)){
            int n=0;for(int id:options[c])if(!(candidates[c][id].negative & ~occupied))++n;
            if(!n)return;
            if(n<best){chosen=c;best=n;}
        }
        if(chosen<0)throw std::logic_error("too many choices");
        int active=columns | (1<<chosen);
        for(int id:options[chosen]){
            const auto &v=candidates[chosen][id];
            if(v.negative & ~occupied)continue;
            Options next;
            bool viable=true;
            for(int c=0;c<9 && viable;++c)if(!(active>>c&1)){
                auto &pool=next[c];
                pool.reserve(options[c].size()/2);
                for(int j:options[c])if(matches(v.entry,candidates[c][j].entry,target[chosen][c]))
                    pool.push_back(j);
                viable=!pool.empty();
            }
            if(viable){
                selected[chosen]=v;
                dfs(active,occupied|v.support,next);
                if(capped || solutions>=solutionLimit)return;
            }
        }
    }
    void run(){
        Options options;
        for(int c=0;c<9;++c){
            SignedColumn v;enumerate(c,0,0,v);
            for(int j=0;j<int(candidates[c].size());++j)options[c].push_back(j);
        }
        dfs(0,0,options);
    }
};

int main(int argc,char **argv){
    if(argc!=7)return 2;
    std::ifstream factors(argv[1]),grams(argv[2]);std::ofstream signedOut(argv[6]);
    std::vector<Gram> gs;
    for(;;){
        Gram g;
        if(!(grams>>g[0][0]))break;
        for(int i=0;i<9;++i)for(int j=0;j<9;++j)if(i||j)if(!(grams>>g[i][j]))return 2;
        gs.push_back(g);
    }
    int maxRows=std::stoi(argv[3]),budget=std::stoi(argv[4]),samples=std::stoi(argv[5]);
    int exactNo=0,withSolution=0,incomplete=0,total=0,found=0,unexhausted=0;
    for(int i=1;i<=maxRows;++i){
        int skeleton;if(!(factors>>skeleton))break;
        Factor f(i,budget,samples,signedOut);
        f.target=gs.at(skeleton-1);
        for(auto &r:f.counts)for(int &x:r)if(!(factors>>x))return 2;
        f.run();++total;found+=f.solutions;
        if(f.capped || f.solutions>=samples)++unexhausted;
        if(f.solutions)++withSolution;else if(f.capped)++incomplete;else ++exactNo;
        if(i%25==0||i==maxRows)std::cout<<"matrices "<<total<<" excluded "<<exactNo<<" with signs "<<withSolution
            <<" capped without signs "<<incomplete<<" signs saved "<<found<<" unexhausted "<<unexhausted<<std::endl;
    }
    if(unexhausted || total!=maxRows)return 1;
}
