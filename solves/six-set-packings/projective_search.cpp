// Search arbitrary 58-point sets in PG(2,11). A line with at least six points
// supports one block; eleven or twelve points support two. Distinct lines
// meet once, so these local optima can be realized simultaneously.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>

constexpr int q=11, N=133, v=58;
using Word=std::uint64_t;
using Line=std::array<int,12>;
int blocks(int n) { return (n>=6)+(n>=11); }
struct Search {
    std::array<Line,N> lines{},through{};
    std::array<std::array<int,N>,N> join{};
    std::array<int,N> sizes{}, tabu{};
    std::array<bool,N> chosen{}, bestSet{};
    int best=0;
    std::mt19937 rng;
    explicit Search(unsigned seed) : rng(seed) {
        for (int d=0;d<=q;++d) for(int a=0;a<q;++a) {
            Line &line=lines[d*q+a];
            for (int i=0;i<q;++i) line[i]=d==q ? a*q+i : i*q+(d*i+a)%q;
            line[q]=121+d;
        }
        std::iota(lines[132].begin(),lines[132].end(),121);
        std::array<int,N> count{};
        for(int l=0;l<N;++l) for(int p:lines[l]) {
            through[p][count[p]++]=l;
            for(int t:lines[l]) join[p][t]=l;
        }
        if(!std::all_of(count.begin(),count.end(),[](int d){return d==12;})) throw std::logic_error("plane incidences");
    }
    unsigned pick(unsigned size) { return std::uniform_int_distribution<unsigned>(0,size-1)(rng); }
    void setPoint(int p,bool on) {
        chosen[p]=on;
        for(int l:through[p]) sizes[l]+=on?1:-1;
    }
    void record(const char *path) {
        best=0; for(int s:sizes) best+=blocks(s);
        bestSet=chosen;
        std::array<int,N> labels{}; int label=0;
        for(int p=0;p<N;++p) if(chosen[p]) labels[p]=label++;
        std::vector<Word> result;
        for(auto &line:lines) {
            std::vector<int> row;
            for(int p:line) if(chosen[p]) row.push_back(labels[p]);
            auto add=[&](int at) { Word w=0; for(int i=0;i<6;++i) w|=Word(1)<<row[at+i]; result.push_back(w); };
            if(row.size()>=6) add(0);
            if(row.size()>=11) add(int(row.size())-6);
        }
        if(label!=v || int(result.size())!=best) throw std::logic_error("score mismatch");
        for(size_t i=0;i<result.size();++i) for(size_t j=0;j<i;++j)
            if(std::popcount(result[i]&result[j])>1) throw std::logic_error("overlap");
        std::ofstream out(path); out << "$BASE=16\n";
        for(Word w:result) out << std::hex << w << '\n';
        if(!out) throw std::runtime_error("output");
    }
    void run(int steps,const char *path) {
        std::array<int,N> permutation; std::iota(permutation.begin(),permutation.end(),0);
        std::shuffle(permutation.begin(),permutation.end(),rng);
        for(int i=0;i<v;++i)setPoint(permutation[i],true);
        int last=0; std::array<int,13> secondary{};
        for(int t=0;t<=steps;++t) {
            int score=0; for(auto s:sizes) score+=blocks(s);
            if(score>best){record(path);last=t;}
            if(t==steps || best>=100)break;
            if(t-last>350) {
                for(int p=0;p<N;++p) if(chosen[p]!=bestSet[p])setPoint(p,bestSet[p]);
                for(int k=0;k<7;++k){int x,y;do{x=pick(N);}while(!chosen[x]);do{y=pick(N);}while(chosen[y]);setPoint(x,false);setPoint(y,true);}
                last=t;
            }
            if(t%31==0) for(int s=0;s<=12;++s) secondary[s]=pick(10);
            auto value=[&](int s){return 150*blocks(s)+secondary[s];};
            std::array<int,N> delta{},correction{};
            for(int l=0;l<N;++l){int s=sizes[l],up=s<12?value(s+1)-value(s):0,down=s?value(s-1)-value(s):0;
                correction[l]=-up-down;
                for(int p:lines[l]) delta[p]+=chosen[p]?down:up;
            }
            std::array<int,v> inside{};std::array<int,N-v> outside{};int i=0,j=0;
            for(int p=0;p<N;++p) {if(chosen[p])inside[i++]=p;else outside[j++]=p;}
            int maxGain=-100000,remove=-1,add=-1;unsigned ties=0;
            for(int x:inside) if(tabu[x]<=t) for(int y:outside) if(tabu[y]<=t){
                int gain=delta[x]+delta[y]+correction[join[x][y]];
                if(gain<maxGain)continue;
                if(gain>maxGain){maxGain=gain;ties=0;}
                if(!pick(++ties)){remove=x;add=y;}
            }
            setPoint(remove,false);setPoint(add,true);
            tabu[remove]=t+3+pick(7);tabu[add]=t+3+pick(7);
        }
        std::cout << "best line-supported blocks " << best << '\n';
    }
};
int main(int argc,char **argv){if(argc!=4)return 2;Search(std::stoul(argv[1])).run(std::stoi(argv[2]),argv[3]);}
