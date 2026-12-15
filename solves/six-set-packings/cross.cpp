// Independent check by direct incidences, maximal orbit representatives,
// disjoint groups of owners and a forward extension search.
// The input validation and orbit accounting are shared with tally.cpp.
#include <array>
#include <bit>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using word=std::uint64_t;
using Perm=std::array<unsigned,58>;
word image(word w, const Perm& p) {
    word out=0;
    while (w) {
        out|=word(1)<<p[std::countr_zero(w)];
        w&=w-1;
    }
    return out;
}
#include <stdexcept>
using std::vector;
using Owners = unsigned __int128;
struct Item {
    word block;
    word lo, hi;
    Item(word b, Owners f):block(b),lo(word(f)),hi(word(f>>64)) {}
    Owners owners() const { return lo | (Owners(hi)<<64); }
};
int weight(Owners x) {
    return std::popcount(word(x)) + std::popcount(word(x>>64));
}
int take(Owners &x) {
    int i=word(x)?std::countr_zero(word(x)):64+std::countr_zero(word(x>>64));
    x&=x-1;
    return i;
}
unsigned binom[100][5]{};
using Keys=std::array<vector<vector<unsigned>>,5>;
void post(Keys &index,int h,unsigned anchor,Owners avail,unsigned id,int j=1) {
    if(j>h) {
        index[h][id].push_back(anchor);
        return;
    }
    while(avail) {
        int a=take(avail);
        post(index,h,anchor,avail,id+binom[a][j],j+1);
    }
}
// The first h increasing elements are ranked among the h-subsets of 0,...,98.
unsigned consume(Owners &x,int h) {
    unsigned id=0;
    for(int j=1;j<=h;++j)id+=binom[take(x)][j];
    return id;
}
int group_size(int r,int s) {
    return std::min(4,s/(11-r));
}
bool extend(const vector<Item>& list,int want,int left,Owners used) {
    if(want==0)return true;
    if(int(list.size())<want)return false;
    if(want==1)return true; // all items passed the checks against the prefix
    for(unsigned i=0;i+want<=list.size();++i) {
        auto &x=list[i];
        int cost=weight(x.owners()&~used);
        if(cost>left)throw std::logic_error("budget");
        Owners more=used|x.owners();
        vector<Item> tail;
        for(unsigned t=i+1;t<list.size();++t) {
            if(int(tail.size()+list.size()-t)<want-1)break;
            auto &y=list[t];
            if(std::popcount(x.block&y.block)<2 && weight(y.owners()&~more)<=left-cost)
                tail.push_back(y);
        }
        if(extend(tail,want-1,left-cost,more))return true;
    }
    return false;
}
int main(int argc,char** argv) {
    if(argc!=3)return 2;
    std::ifstream list(argv[1]),perms(argv[2]);
    std::string header;
    if(!(list>>header) || header!="$BASE=16")return 2;
    std::set<word> old;
    for(word w;list>>std::hex>>w;) {
        if(w>>58 || std::popcount(w)!=6)return 2;
        for(word v:old)if(std::popcount(w&v)>1)return 2;
        old.insert(w);
    }
    if(old.size()!=99 || !list.eof())return 2;
    std::vector<word> seed(old.begin(),old.end());
    std::set<Perm> group;
    Perm p;
    while(perms>>p[0]) {
        for(int i=1;i<58;++i)if(!(perms>>p[i]))return 2;
        auto x=p;
        std::sort(x.begin(),x.end());
        for(int i=0;i<58;++i)if(x[i]!=unsigned(i))return 2;
        for(word v:old)if(!old.count(image(v,p)))return 2;
        if(!group.insert(p).second)return 2;
    }
    if(group.size()!=72 || !perms.eof())return 2;
    for(auto& a:group)for(auto& b:group) {
        Perm c;
        for(int i=0;i<58;++i)c[i]=a[b[i]];
        if(!group.count(c))return 2;
    }

    for(int i=0;i<=99;++i) {
        binom[i][0]=1;
        for(int j=1;j<=4 && j<=i;++j)binom[i][j]=binom[i-1][j]+binom[i-1][j-1];
    }
    auto get=[&](word x) {
        Owners o=0;
        for(unsigned b=0;b<99;++b) if(std::popcount(x&seed[b])>=2)o|=Owners(1)<<b;
        return o;
    };
    std::array<vector<Item>,11> reps;
    std::array<std::uint64_t,11> num{};
    unsigned all=0;
    for(word x=63;x<(word(1)<<58);) {
        ++all;
        if(!old.count(x)) {
            Owners o=get(x);
            int r=weight(o);
            if(r<3)throw std::logic_error("unexpected low cost");
            if(r<=10) {
                ++num[r];
                if(std::none_of(group.begin(),group.end(),[&](auto &a){return image(x,a)>x;}))
                    reps[r].emplace_back(x,o);
            }
        }
        word low=x&-x, carry=x+low;
        x=carry|(((carry^x)>>2)/low);
    }
    if(all!=40475358u)return 2;
    for(int r=3;r<=10;++r) {
        const auto &anchors=reps[r];
        unsigned batch=(r==5?80:(r==6?320:(r==7?4500:unsigned(anchors.size()))));
        std::uint64_t pairs[11]{},enough[11]{};
        for(unsigned start=0;start<anchors.size();start+=batch) {
            unsigned count=std::min(batch,unsigned(anchors.size())-start);
            Keys idx;
            vector<vector<Item>> neighbors(count);
            vector<word> stamp(count);
            for(int s=3;s<=r;++s) {
                int h=group_size(r,s);
                if(!idx[h].empty())continue;
                idx[h].resize(binom[99][h]);
                for(unsigned a=0;a<count;++a)post(idx,h,a,anchors[start+a].owners(),0);
            }
            for(int s=3;s<=r;++s) {
                // At most 10-r owners can fall outside the anchor.
                // Among 11-r disjoint groups one must be contained in it.
                int h=group_size(r,s);
                std::uint64_t seen=0;
                for(auto y:reps[s]) {
                    vector<word> orbit;
                    for(auto &g:group)orbit.push_back(image(y.block,g));
                    std::sort(orbit.begin(),orbit.end());
                    orbit.erase(std::unique(orbit.begin(),orbit.end()),orbit.end());
                    seen+=orbit.size();
                    for(word x:orbit) {
                        Owners o=get(x),u=o;
                        if(weight(o)!=s)throw std::logic_error("orbit");
                        for(int j=0;j<(h?11-r:1);++j) {
                            unsigned id=consume(u,h);
                            for(unsigned a:idx[h][id]) {
                                if(stamp[a]==x)continue;
                                stamp[a]=x;
                                auto &A=anchors[start+a];
                                if(std::popcount(x&A.block)>1)continue;
                                Owners rem=o&~A.owners();
                                if(weight(rem)<=10-r)neighbors[a].emplace_back(x,rem);
                            }
                        }
                    }
                }
                if(seen!=num[s])throw std::logic_error("orbit size");
            }
            for(auto &list:neighbors) {
                std::sort(list.begin(),list.end(),[](auto &x,auto &y) {
                    return weight(x.owners())>weight(y.owners());
                });
                for(int k=r;k<=10;++k) {
                    vector<Item> q;
                    for(auto &x:list)if(weight(x.owners())<=k-r)q.push_back(x);
                    pairs[k]+=q.size();
                    enough[k]+=int(q.size())>=k-1;
                    if(extend(q,k-1,k-r,0)) {
                        std::cout<<"exchange for budget "<<k<<std::endl;
                        return 1;
                    }
                }
            }
        }
        for(int k=r;k<=10;++k)
            std::cout<<k<<" "<<r<<" "<<num[r]<<" "<<anchors.size()<<" "<<enough[k]<<" "<<pairs[k]<<std::endl;
    }
    std::cout<<"no exchanges through ten"<<std::endl;
}
