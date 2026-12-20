// Independent row-by-row enumeration. A domain holds the admissible columns
// separately for a row-centered pair and a column-centered pair.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>
using Word=std::uint64_t;
using Matrix=std::vector<Word>;
struct Pair{int row,col,center;};
struct Domain{int row;std::array<Word,2> cols;};
using Stats=std::map<std::tuple<int,int,int>,int>;
Word bit(int v){return Word{1}<<v;}

Matrix build(const std::array<int,6>& arms,int output){
    // Build six arm truth tables and all three gate truth tables in parallel.
    std::array<Word,3> g{};
    for(int i=0;i<3;++i){
        std::array<Word,2> a{};
        for(int s=0;s<2;++s){
            for(int w=0;w<64;++w) if(w & (1<<(2*i+s))) a[s]|=bit(w);
            for(int j=0;j<i;++j) if(arms[2*i+s]&(1<<j)) a[s]|=g[j];
        }
        g[i]=a[0]&a[1];
    }
    Word truth=0;
    for(int i=0;i<3;++i) if(output&(1<<i)) truth|=g[i];
    std::vector<int> labels;
    std::set<Word> signatures;
    for(int w=0;w<64;++w) if(!(truth&bit(w))){
        Word sig=0;
        for(int v=0;v<64;++v)
            if(!(truth&bit(v)) && (truth&bit(v|w))) sig|=bit(v);
        if(sig && signatures.insert(sig).second) labels.push_back(w);
    }
    Matrix h(labels.size());
    for(size_t i=0;i<labels.size();++i) for(size_t j=0;j<labels.size();++j)
        if(truth&bit(labels[i]|labels[j])) h[i]|=bit(int(j));
    return h;
}

void enumerate(const Matrix& h,std::vector<Domain> d,std::vector<Pair>& pairs,Stats& stats){
    const int needed=10-int(pairs.size());
    if(needed==0){
        Word center_rows=0,center_cols=0,leaf_rows=0,leaf_cols=0;
        for(auto p:pairs){
            (p.center==0?center_rows:leaf_rows)|=bit(p.row);
            (p.center==1?center_cols:leaf_cols)|=bit(p.col);
        }
        Word forbidden_cols=0;
        for(size_t i=0;i<h.size();++i) if(leaf_rows&bit(int(i))) forbidden_cols|=h[i];
        int crosses=0,residue=0;
        for(size_t i=0;i<h.size();++i){
            if(center_rows&bit(int(i))) crosses+=std::popcount(h[i]&center_cols);
            if(!(h[i]&leaf_cols)) residue+=std::popcount(h[i]&~forbidden_cols);
        }
        ++stats[{std::popcount(center_rows),crosses,residue}];return;
    }
    std::erase_if(d,[](auto x){return !(x.cols[0]|x.cols[1]);});
    if(int(d.size())<needed)return;
    Word possible=0;
    for(auto x:d) possible|=x.cols[0]|x.cols[1];
    if(std::popcount(possible)<needed)return;
    auto picked=std::min_element(d.begin(),d.end(),[](auto x,auto y){
        return std::popcount(x.cols[0])+std::popcount(x.cols[1]) <
               std::popcount(y.cols[0])+std::popcount(y.cols[1]);});
    const Domain x=*picked;d.erase(picked);
    enumerate(h,d,pairs,stats);  // This row is unused.
    for(int orient=0;orient<2;++orient) for(Word m=x.cols[orient];m;m&=m-1){
        int j=std::countr_zero(m); Word used_col=bit(j);
        auto next=d;
        for(auto& y:next){
            for(int future=0;future<2;++future){
                y.cols[future]&=~used_col;
                if(!(orient==0 && future==1)) y.cols[future]&=~h[x.row];
                if((h[y.row]&used_col) && !(future==0 && orient==1)) y.cols[future]=0;
            }
        }
        pairs.push_back({x.row,j,orient});enumerate(h,next,pairs,stats);pairs.pop_back();
    }
}

int main(){
    std::map<Matrix,Stats> cache;Stats weighted;
    int circuits=0,largest=0,capable=0;
    for(int a=0;a<2;++a) for(int b=0;b<2;++b)
    for(int c=0;c<4;++c) for(int d=0;d<4;++d) for(int out=1;out<8;++out){
        Matrix h=build({0,0,a,b,c,d},out);
        ++circuits; largest=std::max(largest,int(h.size()));
        if(!cache.contains(h)){
            std::vector<Domain> domains;std::vector<Pair> pairs;Stats stats;
            for(int i=0;i<int(h.size());++i) domains.push_back({i,{h[i],h[i]}});
            enumerate(h,domains,pairs,stats);cache.emplace(h,stats);
        }
        auto& stats=cache.at(h);capable+=!stats.empty();
        for(auto [shape,count]:stats) weighted[shape]+=count;
    }
    std::cout<<"wirings "<<circuits<<", distinct ordered matrices "<<cache.size()
             <<", max nonisolated types "<<largest<<", wirings with ten "<<capable<<"\n";
    for(auto [shape,count]:weighted){
        auto [r,cross,rem]=shape;
        std::cout<<"point centers "<<r<<", crossings "<<cross<<", residual edges "<<rem<<", marked families "<<count<<"\n";
        if(cross!=12 || rem!=0) throw std::logic_error("extremal shape differs");
    }
    if(circuits!=448 || capable!=20 || weighted.size()!=3)throw std::logic_error("coverage differs");
    return 0;
}
