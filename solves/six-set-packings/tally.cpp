// A second traversal counts conflicts directly and checks every orbit size.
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
    std::array<unsigned,16> hist{},orbits{},generated{};
    for(word w=63;w<(word(1)<<58);) {
        if(!std::binary_search(seed.begin(),seed.end(),w)) {
            unsigned size=0;
            for(word v:seed)size+=std::popcount(w&v)>1;
            if(size>=hist.size())return 2;
            ++hist[size];
            bool rep=true;
            unsigned stab=0;
            for(auto& a:group) {
                auto v=image(w,a);
                if(v<w) {rep=false;break;}
                stab+=v==w;
            }
            if(rep) {
                if(!stab || group.size()%stab)return 2;
                ++orbits[size];
                generated[size]+=group.size()/stab;
            }
        }
        word low=w&-w, carry=w+low;
        w=carry|(((carry^w)>>2)/low);
    }
    if(hist!=generated || std::accumulate(hist.begin(),hist.end(),99u)!=40475358u)return 1;
    for(int i=0;i<=15;++i)std::cout<<i<<" "<<hist[i]<<" "<<orbits[i]<<" "<<generated[i]<<"\n";
}
