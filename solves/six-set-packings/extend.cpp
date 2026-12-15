// Find exchanges against the 99-block packing, without requiring symmetric replacements.
// The anchor is one inserted block with largest individual conflict count.
// All automorphisms supplied are checked on the old family. Even identity alone suffices.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using W = std::uint64_t;
using M = unsigned __int128;
using Perm = std::array<unsigned,58>;
using std::vector;
struct Hash {
    size_t operator()(M x) const {
        W t=W(x) ^ (W(x>>64)*0x9e3779b97f4a7c15ULL);
        t=(t^(t>>30))*0xbf58476d1ce4e5b9ULL;
        t=(t^(t>>27))*0x94d049bb133111ebULL;
        return t^(t>>31);
    }
};
static int card(M n) { return std::popcount(W(n))+std::popcount(W(n>>64)); }
struct Candidate { M mask; W word; };
static W act(W x,const Perm &p) {
    W y=0;
    while (x) { y|=W(1)<<p[std::countr_zero(x)]; x&=x-1; }
    return y;
}
static bool ok(W x,W y) {
    W z=x&y;
    return !(z&(z-1));
}
template<class F> void subsets(M pool,int size,int take,M used,const F &visit) {
    if (!take) {visit(used);return;}
    if (size==take) {visit(used|pool);return;}
    while(size>=take) {
        M z=pool & -pool;pool^=z;
        subsets(pool,--size,take-1,used|z,visit);
    }
}

struct Search {
    vector<W> seed;
    vector<Perm> aut;
    int K;
    vector<vector<Candidate>> by;
    M owner[58][58]{};
    unsigned pos[6]{};
    std::uint64_t visited=0;
    vector<W> picked;
    Search(int k,const char *seedfile,const char *autos): K(k),by(k+1) {
        std::ifstream src(seedfile), input(autos);
        std::string base;
        if (!(src>>base) || base!="$BASE=16") throw std::runtime_error("missing seed");
        for (W w;src>>std::hex>>w;) {
            if (seed.size()>=99 || w>>58 || std::popcount(w)!=6) throw std::runtime_error("invalid block");
            for (W z:seed) if (!ok(w,z)) throw std::runtime_error("reused pair");
            seed.push_back(w);
        }
        if (!src.eof() || seed.size()!=99) throw std::runtime_error("invalid seed length");
        std::sort(seed.begin(),seed.end());
        for(int i=0;i<99;++i) for(int a=0;a<58;++a) if ((seed[i]>>a)&1)
            for(int b=a+1;b<58;++b) if ((seed[i]>>b)&1) owner[a][b]=M(1)<<i;
        Perm p;
        while (input>>p[0]) {
            W seen=0;
            for(int j=0;j<58;++j) {
                if ((j && !(input>>p[j])) || p[j]>=58 || ((seen>>p[j])&1))
                    throw std::runtime_error("bad permutation");
                seen|=W(1)<<p[j];
            }
            for (W z:seed) if(!std::binary_search(seed.begin(),seed.end(),act(z,p)))
                throw std::runtime_error("not an automorphism");
            aut.push_back(p);
        }
        if (!input.eof() || aut.empty()) throw std::runtime_error("missing automorphisms");
    }
    void generate(int start=0,int len=0,W w=0,M seen=0) {
        if (len==6) {
            if (!std::binary_search(seed.begin(),seed.end(),w)) by[card(seen)].push_back({seen,w});
            return;
        }
        for(int t=start;t<=58-(6-len);++t) {
            M cost=seen;
            for(int i=0;i<len;++i) cost|=owner[pos[i]][t];
            if(card(cost)>K) continue;
            pos[len]=t;generate(t+1,len+1,w|(W(1)<<t),cost);
        }
    }
    // Sift by the union bound and compatibility with the chosen prefix.
    bool dfs(const vector<Candidate> &pool, M used, int need) {
        ++visited;
        if (!need) return true;
        for (int j=int(pool.size())-1;j>=need-1;--j) {
            Candidate v=pool[j];
            M joined=v.mask|used;
            if (card(joined)>K) throw std::logic_error("invalid prefix");
            picked.push_back(v.word);
            if (need==1) return true;
            vector<Candidate> rest;
            for (int i=0;i<j;++i) if(ok(v.word,pool[i].word) && card(joined|pool[i].mask)<=K)
                rest.push_back(pool[i]);
            if(int(rest.size())>=need-1 && dfs(rest,joined,need-1)) return true;
            picked.pop_back();
        }
        return false;
    }
    bool audit(int r,int gain) {
        int d=K-r;
        vector<Candidate> anchors;
        for(auto a:by[r]) {
            bool minimum=true;
            for(const auto &p:aut) if(act(a.word,p)<a.word) {minimum=false;break;}
            if(minimum) anchors.push_back(a);
        }
        vector<vector<Candidate>> pools(anchors.size());
        for(int s=0;s<=r;++s) {
            if(by[s].empty())continue;
            int t=std::max(0,s-d);
            // A feasible additional block with s owners must share at least t with the anchor.
            if(d==0) {
                std::unordered_multimap<M,W,Hash> all;
                all.reserve(by[s].size());
                for(auto c:by[s]) all.emplace(c.mask,c.word);
                for(unsigned i=0;i<anchors.size();++i) {
                    auto a=anchors[i];
                    subsets(a.mask,r,s,0,[&](M z) {
                        auto [j,end]=all.equal_range(z);
                        for(;j!=end;++j) if(ok(a.word,j->second)) pools[i].push_back({z,j->second});
                    });
                }
            } else {
                std::unordered_map<M,vector<unsigned>,Hash> index;
                for(unsigned i=0;i<anchors.size();++i)
                    subsets(anchors[i].mask,r,t,0,[&](M z){index[z].push_back(i);});
                vector<W> last(anchors.size(),0);
                for(auto c:by[s]) {
                    subsets(c.mask,s,t,0,[&](M z) {
                        auto at=index.find(z);
                        if (at==index.end())return;
                        for(unsigned i:at->second) {
                            if(last[i]==c.word)continue;
                            last[i]=c.word;
                            if(ok(c.word,anchors[i].word))pools[i].push_back(c);
                        }
                    });
                }
            }
        }
        std::uint64_t edges=0, active=0;
        for(unsigned i=0;i<anchors.size();++i) {
            auto a=anchors[i];
            auto &ps=pools[i];
            edges+=ps.size();
            if(int(ps.size())<K+gain-1) continue;
            ++active;
            std::sort(ps.begin(),ps.end(),[&](auto x,auto y){
                return card(x.mask|a.mask)<card(y.mask|a.mask);
            });
            picked={a.word};
            if(dfs(ps,a.mask,K+gain-1))return true;
        }
        std::cout<<"maximum "<<r<<" candidates "<<by[r].size()<<" anchors "<<anchors.size()
                 <<" qualifying "<<active<<" pool entries "<<edges<<" cumulative nodes "<<visited<<std::endl;
        return false;
    }
    void witness(int gain) const {
        if (picked.size()!=unsigned(K+gain))throw std::logic_error("short witness");
        std::cout<<"new";
        for(auto w:picked) {
            if(std::binary_search(seed.begin(),seed.end(),w)) throw std::logic_error("old word");
            for(auto u:picked) if(w!=u && !ok(w,u))throw std::logic_error("overlap");
            if(std::count(picked.begin(),picked.end(),w)!=1)throw std::logic_error("repetition");
            std::cout<<' '<<std::hex<<w;
        }
        int gone=0;
        std::cout<<"\nold";
        for(W x:seed) if(std::any_of(picked.begin(),picked.end(),[=](W y){return !ok(x,y);})) {
            ++gone;std::cout<<' '<<std::hex<<x;
        }
        if(gone>K)throw std::logic_error("too many deletions");
        std::cout<<std::dec<<"\nremovals "<<gone<<" additions "<<picked.size()<<std::endl;
    }
};
#ifndef EXCHANGE_LIBRARY
int main(int argc,char** argv) {
    if(argc!=5)return 2;
    int k=std::stoi(argv[3]),gain=std::stoi(argv[4]);
    if(k<1 || k>10 || gain<0 || gain>1)return 2;
    Search search(k,argv[1],argv[2]);
    search.generate();
    std::cout<<"budget "<<k<<" gain "<<gain<<" validated automorphisms "<<search.aut.size()<<std::endl;
    for(int r=0;r<=k;++r) if(!search.by[r].empty() && search.audit(r,gain)) {
        search.witness(gain);
        return 0;
    }
    std::cout<<"no family of "<<k+gain<<" fresh blocks with at most "<<k<<" owners\n";
}
#endif
