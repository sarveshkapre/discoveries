// Check the two barriers for 100 million terms without a polynomial transform.
// This program is independent of the recurrence check. It expects the same input.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <vector>
using N=std::uint32_t;
using Vec=std::vector<std::uint8_t>;

static void check(bool ok) {
    if (!ok) throw std::runtime_error("unexpected certificate data");
}

// Terms below the target and their complements, with multiplicity.
static N count(const Vec &f,N m,N t) {
    const N start=t>m ? t-m : 0;
    N hi=(t+1)/2;
    check(hi-start<=150000);
    N acc=0;
    for (N j=start;j<hi;++j) acc+=N(f[j])*N(f[t-j]);
    if (t%2==0 && f[hi]>=2) acc+=N(f[hi])*(f[hi]-1)/2;
    return acc;
}

int main() {
    constexpr N n=100000000,m=70741034;
    constexpr N low=15667,right=141395781,second=141444399;
    Vec f(m+1,0);
    N t=0,latest=0;
    for (N i=1;i<=n;++i) {
        t=0;
        for (N j=0;j<4;++j) {
            const int b=std::getchar();
            check(b>=0);
            t+=N(b)<<(8*j);
        }
        check(t<=m && f[t]<11);
        ++f[t];
        if (t<low) latest=i;
    }
    check(std::getchar()==EOF && !std::ferror(stdin) && f[m] && f[0]==2 && f[1]==1);
    check(f[5]==0 && f[9]==0 && t==70709568 && latest==22756);
    N missing=0;
    for (N i=0;i<low;++i) missing+=!f[i];
    std::cout<<"last below "<<low<<" at one-based index "<<latest
             <<", missing "<<missing<<" of "<<low<<" nonnegative values\n";
    check(missing==3836);
    N d=0, quick=0, direct=0;
    // D counts occupied values in the interval [max(0,t-m),min(t,m)].
    // Its complementary pairs and possible midpoint form ceil(length/2)
    // boxes. Each occupied place beyond that many gives a witness.
    for (N x=0;x<=second;++x) {
        if (x<=m) d+=(f[x]!=0);
        else d-=(f[x-m-1]!=0);
        if (x<6) continue;
        const N need=(low<=x && x<=right) ? low-2 : 8;
        const N width=1+(x<=m ? x : 2*m-x);
        if (d>=(width+1)/2+need) ++quick;
        else {
            check(count(f,m,x)>=need);
            ++direct;
        }
    }
    check(quick+direct==second-5);
    check(count(f,m,15722)==low-2 && count(f,m,right+1)==15587 &&
          count(f,m,second+1)==7);
    std::cout<<"support certificates "<<quick<<", direct checks "<<direct<<"\n"
             <<"H(15722) = 15665, H(141395782) = 15587, H(141444400) = 7\n";
}
