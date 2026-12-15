// Enumerate internally compatible cyclic block orbits and their conflicts with a seed.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Word=std::uint64_t;
using Mask=std::uint32_t;
struct OrbitSystem {
    std::array<int,58> p{};
    std::array<std::array<Word,256>,8> table{};
    Mask covers[58][58]{};
    int pairIndex[58][58], pairCount=0;
    std::map<Word,int> old;
    std::vector<int> weights;
    explicit OrbitSystem(std::istream &permutation,std::istream &seed){
        std::set<int> images;
        for(int &x:p){if(!(permutation>>x)||x<0||x>=58||!images.insert(x).second)throw std::logic_error("bad permutation");}
        for(int j=0;j<8;++j)for(int v=1;v<256;++v){
            int b=std::countr_zero((unsigned)v),q=8*j+b;
            table[j][v]=table[j][v&(v-1)]|(q<58?Word(1)<<p[q]:0);
        }
        for(int x=0;x<58;++x){int y=x;for(int i=0;i<6;++i)y=p[y];if(y!=x)throw std::logic_error("not order dividing six");}
        for(auto &r:pairIndex)std::fill(r,r+58,-1);
        for(int x=0;x<58;++x)for(int y=0;y<x;++y)if(pairIndex[x][y]<0){
            int a=x,b=y;
            for(int i=0;i<6;++i){pairIndex[a][b]=pairIndex[b][a]=pairCount;a=p[a];b=p[b];}
            ++pairCount;
        }
        std::set<Word> words;
        std::string s;
        while(seed>>s)if(s!="$BASE=16"){
            Word w=std::stoull(s,nullptr,16);
            if(std::popcount(w)!=6||w>>58||!words.insert(w).second)throw std::logic_error("bad seed");
        }
        if(words.size()!=99)throw std::logic_error("expected 99 participants");
        for(Word w:words)if(!old.count(w)){
            if (weights.size()>=21) throw std::logic_error("orbit count");
            int id=weights.size(),n=0;Word v=w;
            do{
                if(!words.count(v))throw std::logic_error("permutation does not preserve seed");
                old.emplace(v,id);++n;
                for(Word m=v;m;m&=m-1)for(Word a=m&(m-1);a;a&=a-1){
                    int x=std::countr_zero(m),y=std::countr_zero(a);
                    if(covers[x][y])throw std::logic_error("seed repeats a pair");
                    covers[x][y]=covers[y][x]=Mask(1)<<id;
                }
                v=shift(v);
            }while(v!=w);
            weights.push_back(n);
        }
        if(weights.size()!=21||pairCount>320)throw std::logic_error("unexpected orbit inventory");
    }
    Word shift(Word w)const{
        Word s=0;
        for(int j=0;j<8;++j){s|=table[j][w&255];w>>=8;}
        return s;
    }
    void enumerate(int limit,std::ostream &out)const{
        for(int x:weights)out<<x<<' ';out<<'\n';
        std::map<int,int> counts;
        Word w=63;
        while(w<(Word(1)<<58)){
            int length=1;Word v=shift(w);
            while(v>w && std::popcount(w&v)<=1){v=shift(v);++length;}
            if(v==w && !old.count(w)){
                Mask conflicts=0;std::array<int,15> support{};int used=0;
                for(Word m=w;m;m&=m-1)for(Word a=m&(m-1);a;a&=a-1){
                    int x=std::countr_zero(m),y=std::countr_zero(a);
                    conflicts|=covers[x][y];support[used++]=pairIndex[x][y];
                }
                int number=std::popcount(conflicts);
                ++counts[number];
                if(number<=limit){
                    std::sort(support.begin(),support.end());
                    out<<std::hex<<w<<' '<<conflicts<<std::dec<<' '<<length;
                    auto end=std::unique(support.begin(),support.end());
                    for(auto it=support.begin();it!=end;++it)out<<' '<<*it;
                    out<<'\n';
                }
            }
            Word low=w & -w, next=w+low;
            w=next|(((w^next)>>2)/low);
        }
        for(auto [k,v]:counts)std::cout<<k<<' '<<v<<'\n';
    }
};
#ifndef PACKING_ORBIT_LIBRARY
int main(int argc,char **argv){
    if(argc!=5)return 2;
    std::ifstream p(argv[1]),s(argv[2]);std::ofstream out(argv[4]);
    OrbitSystem system(p,s);system.enumerate(std::stoi(argv[3]),out);
    if(!out) return 2;
}
#endif
