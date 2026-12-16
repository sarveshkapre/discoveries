#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using P=std::array<int,7>;
int code(const P& p){int z=0;for(int v:p)z=(z<<3)+v;return z;}
int lis(const P& p){int a[7],n=0;for(int x:p){auto t=std::lower_bound(a,a+n,x);if(t==a+n)n++;*t=x;}return n;}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    P p;std::iota(p.begin(),p.end(),0);std::vector<P> ps;
    do{ps.push_back(p);}while(std::next_permutation(p.begin(),p.end()));
    int N=ps.size(),words=(N+63)/64;
    std::vector<uint8_t> sizes(1<<21);std::array<int,8> tails={};
    for(auto a:ps){int k=lis(a);sizes[code(a)]=k;for(int j=1;j<=k;j++)tails[j]++;}
    const int order[7]={4,3,5,2,6,7,1};
    std::vector<uint64_t> left(N*7*words),right(left.size());
    for(int i=0;i<N;i++){
        for(int j=0;j<N;j++){
            int l=0,r=0;
            for(int k=0;k<7;k++){l=(l<<3)+ps[j][ps[i][k]];r=(r<<3)+ps[i][ps[j][k]];}
            int L=sizes[l],R=sizes[r];
            for(int d=0;d<7;d++){
                int k=order[d];bool flip=2*tails[k]>N;
                size_t idx=(i*7+d)*words+(j>>6);auto bit=uint64_t(1)<<(j&63);
                if((L>=k)!=flip)left[idx]|=bit;
                if((R>=k)!=flip)right[idx]|=bit;
            }
        }
    }
    auto deficit=[&](int i,int j,int limit){
        int total=0;
        for(int d=0;d<7;d++){
            auto a=left.data()+(i*7+d)*words,b=right.data()+(j*7+d)*words;
            for(int w=0;w<words;w++)total+=__builtin_popcountll(a[w]&b[w]);
            if(total>=limit)break;
        }
        return total;
    };
    int upper=0;for(int k=1;k<=7;k++)upper+=std::min(N,2*tails[k]);
    int best=deficit(0,N-1,upper),rev=best,win_i=0,win_j=N-1;
    std::cout<<"initial "<<upper<<" "<<rev<<std::endl;
    for(int i=0;i<N;i++){
        for(int j=0;j<N;j++){
            int score=deficit(i,j,best);
            if(score<best){best=score;win_i=i;win_j=j;}
        }
        if(i%1000==0)std::cout<<i<<" "<<best<<std::endl;
    }
    int total=0;
    for(const auto& x:ps){
        P a,b;for(int k=0;k<7;k++){a[k]=x[ps[win_i][k]];b[k]=ps[win_j][x[k]];}
        total+=std::max(lis(a),lis(b));
    }
    if(total!=upper-best)return 2;
    std::ofstream out(argv[1]);out<<"n,N,upper,reverse,best,left,right,checked\n7,"<<N<<','<<upper<<','<<upper-rev<<','<<total<<','<<win_i<<','<<win_j<<','<<N*N<<'\n';
    std::cout<<total<<" / "<<7*N<<std::endl;
}
