// Enumerate undirected Hamilton cycles once, then intersect survival bitsets
// for every set of d deleted edges in K_(m+1), 2 <= m <= 8, 0 <= d <= m-2.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Word = uint64_t;
using Row = vector<Word>;
#ifndef NDEBUG
long long fac(int a) { return a ? a*fac(a-1) : 1; }
long long choose(int a,int b) {
    long long c=1;
    for (int i=1;i<=b;i++) c=c*(a+1-i)/i;
    return c;
}
struct Trial {
    int m, edges, words;
    int ix[9][9]{};
    vector<Row> survive, pool;
    vector<long long> cases, opt, best;
    explicit Trial(int v):m(v),edges(v*(v+1)/2),words((fac(v)/2+63)/64),
          survive(edges,Row(words)),pool(m,Row(words)),cases(m),opt(m),best(m,fac(v)){
        int e=0;
        for(int i=0;i<=m;i++)for(int j=0;j<i;j++) ix[i][j]=ix[j][i]=e++;
        vector<int> perm(m);
        iota(perm.begin(),perm.end(),1);
        int c=0;
        do {
            if(perm.front()>=perm.back())continue;
            Word w=Word(1)<<(c%64);
            int at=c/64;
            pool[0][at]|=w;
            int last=0;
            for(int y:perm) {
                survive[ix[last][y]][at]|=w;
                last=y;
            }
            survive[ix[last][0]][at]|=w;
            c++;
        } while(next_permutation(perm.begin(),perm.end()));
        assert(c==fac(m)/2);
        for(auto &r:survive)for(auto &a:r)a=~a;
    }
    void go(int d,int start) {
        auto &src=pool[d];
        long long n=0;
        for(Word a:src)n+=__builtin_popcountll(a);
        cases[d]++;
        if(n<best[d]){best[d]=n;opt[d]=0;}
        opt[d]+=n==best[d];
        if(d==m-2)return;
        for(int j=start;j<edges;j++) {
            auto &dst=pool[d+1];
            auto &mask=survive[j];
            for(int t=0;t<words;t++)dst[t]=src[t]&mask[t];
            go(d+1,j+1);
        }
    }
    void verify() {
        go(0,0);
        for(int i=0;i<=m-2;i++) {
            assert(cases[i]==choose(edges,i));
            assert(best[i]==choose(m-i,2)*fac(m-2));
            long long families=i==0 ? 1 : i==1 ? edges : (m+1)*choose(m,i);
            if(i==3)families+=choose(m+1,3);
            assert(opt[i]==families);
            cout<<m<<' '<<i<<' '<<cases[i]<<' '<<best[i]<<' '<<opt[i]<<'\n';
        }
    }
};
int main() {
    for(int i=2;i<=8;i++)Trial(i).verify();
}
#else
#error Enable assertions.
#endif
