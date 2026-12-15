// Search all sets of at most k deleted seed orbits. A color class consists of
// mutually conflicting replacement orbits, so its largest weight bounds its contribution.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using Word=std::uint64_t;
using Mask=std::uint32_t;
struct Candidate{
    Word word; int weight; std::array<Word,5> support{};
    bool conflict(const Candidate &other)const{
        for(int j=0;j<5;++j)if(support[j]&other.support[j])return true;
        return false;
    }
};

struct Exchange{
    std::vector<int> weights;
    std::vector<Candidate> list;
    std::vector<std::vector<int>> buckets;
    std::vector<int> path;
    std::uint64_t nodes=0;
    Mask removed=0;
    std::ostream &out;
    int saved=0,quota;
    Exchange(std::istream &in,std::ostream &destination,int maximum):out(destination),quota(maximum){
        std::string line;
        if(!std::getline(in,line))throw std::logic_error("no header");
        std::istringstream head(line);int k;
        while(head>>k)weights.push_back(k);
        if(weights.size()!=21)throw std::logic_error("unexpected seed orbit count");
        buckets.resize(1u<<weights.size());
        while(std::getline(in,line)){
            std::istringstream row(line);Mask conflicts;Candidate c{};
            if(!(row>>std::hex>>c.word>>conflicts>>std::dec>>c.weight))throw std::logic_error("invalid orbit");
            while(row>>k){if(k<0||k>=320)throw std::logic_error("invalid pair orbit");c.support[k/64]|=Word(1)<<(k%64);}
            if(conflicts>=buckets.size())throw std::logic_error("bad mask");
            buckets[conflicts].push_back(list.size());list.push_back(c);
        }
    }
    bool dfs(const std::vector<int> &pool,int needed){
        ++nodes;
        if(needed<=0){
            out<<std::hex<<removed;
            for(int i:path)out<<' '<<list[i].word;
            out<<std::dec<<std::endl;++saved;return true;
        }
        std::vector<std::vector<int>> colors;
        std::vector<int> maxima;
        for(int v:pool){
            size_t k=0;
            for(;k<colors.size();++k){
                bool fits=true;
                for(int j:colors[k])if(!list[v].conflict(list[j])){fits=false;break;}
                if(fits)break;
            }
            if(k==colors.size()){colors.emplace_back();maxima.push_back(0);}
            colors[k].push_back(v);maxima[k]=std::max(maxima[k],list[v].weight);
        }
        int bound=0;for(int w:maxima)bound+=w;
        if(bound<needed)return false;
        std::vector<int> ordered;
        for(auto &cl:colors)for(int i:cl)ordered.push_back(i);
        for(int c=int(colors.size())-1;c>=0 && bound>=needed;--c){
            for(size_t k=0;k<colors[c].size();++k){
                int v=ordered.back();ordered.pop_back();
                std::vector<int> next;
                for(int u:ordered)if(!list[v].conflict(list[u]))next.push_back(u);
                path.push_back(v);
                bool hit=dfs(next,needed-list[v].weight);
                path.pop_back();
                if(hit && saved>=quota)return true;
            }
            bound-=maxima[c];
        }
        return false;
    }
    void run(int first,int last,int delta){
        for(int n=first;n<=last;++n){
            unsigned tested=0,eligible=0;
            for(Mask mask=0;mask<buckets.size();++mask){
                if(std::popcount(mask)!=n)continue;
                ++tested;removed=mask;int needed=delta;
                for(Mask t=mask;t;t&=t-1)needed+=weights[std::countr_zero(t)];
                std::vector<int> pool;int upper=0;
                for(int i:buckets[0]){pool.push_back(i);upper+=list[i].weight;}
                for(Mask t=mask;t;t=(t-1)&mask)for(int i:buckets[t]){
                    pool.push_back(i);upper+=list[i].weight;
                }
                if(upper<needed)continue;
                ++eligible;
                std::sort(pool.begin(),pool.end(),[&](int a,int b){return list[a].weight>list[b].weight;});
                path.clear();
                if(dfs(pool,needed) && saved>=quota){
                    std::cout<<"found "<<saved<<" at "<<n<<" after "<<tested<<" masks\n";return;
                }
            }
            std::cout<<"size "<<n<<" masks "<<tested<<" eligible "<<eligible<<" cumulative nodes "<<nodes
                <<" families "<<saved<<std::endl;
        }
    }
};
int main(int argc,char **argv){
    if(argc!=7)return 2;
    std::ifstream in(argv[1]);std::ofstream out(argv[6]);
    Exchange e(in,out,std::stoi(argv[5]));
    e.run(std::stoi(argv[2]),std::stoi(argv[3]),std::stoi(argv[4]));
}
