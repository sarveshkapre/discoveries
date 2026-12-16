// An online computation for OEIS A399995. The binary stdout is a stream
// of unsigned 32-bit values, least significant byte first. Logs go to stderr.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = std::uint32_t;
using W = std::uint64_t;
using V = std::vector<Z>;
constexpr Z P = 2013265921, GEN = 31;

static void require(bool ok, const char *s) {
    if (!ok) throw std::runtime_error(s);
}
static Z mul(Z x, Z y) { return static_cast<Z>(W(x) * y % P); }
static Z power(Z x, Z y) {
    Z z = 1;
    for (; y; y >>= 1, x = mul(x, x))
        if (y & 1) z = mul(z, x);
    return z;
}

static void transform(V &a, bool invert) {
    const Z n = a.size();
    require(n && !(n & (n-1)) && (P-1)%n == 0, "invalid transform length");
    for (Z i=1, j=0; i<n; ++i) {
        Z bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) std::swap(a[i],a[j]);
    }
    for (Z len=2; len<=n; len*=2) {
        Z omega = power(GEN,(P-1)/len);
        if (invert) omega = power(omega,P-2);
        require(power(omega,len/2)==P-1,"wrong root");
        V powers(len/2,1);
        for (Z j=1; j<len/2; ++j) powers[j]=mul(powers[j-1],omega);
        for (Z i=0; i<n; i+=len) {
            for (Z j=0; j<len/2; ++j) {
                const Z x=a[i+j], y=mul(a[i+j+len/2],powers[j]);
                a[i+j]=x+y>=P ? x+y-P : x+y;
                a[i+j+len/2]=x>=y ? x-y : x+P-y;
            }
        }
    }
    if (invert) {
        const Z scale = power(n,P-2);
        for (Z &x : a) x = mul(x,scale);
    }
}

// The smaller summand is in [2k,4k), split into two tiles.
// The larger summand is in the same tile or one to its right.
struct Scale {
    Z k, next;
    V low[2];
    explicit Scale(Z size) : k(size), next(4*size) {}
    V load(const V &f, Z index) const {
        V z(2*k,0);
        std::copy_n(f.begin()+index*k,k,z.begin());
        transform(z,false);
        return z;
    }
    // New occurrence of t. For each old partner x whose tile has
    // already been computed, add f[x] new pairs to coefficient t+x.
    // This also handles t=x using the old multiplicity of t.
    void correct(Z t, Z high, const V &f, V &wide) {
        if (t<2*k) return;
        const Z j=t/k;
        if (j<4) low[j-2].clear();
        if (high/k<j+2) return;
        Z stop=(high/k-j+1)*k;
        if (j>=4) stop=std::min(stop,4*k);
        stop=std::min(stop,static_cast<Z>(wide.size())-t);
        for (Z x=2*k; x<stop; ++x) wide[t+x]+=f[x];
    }
    void fill(const V &f, V &wide, Z high) {
        while (next<=high) {
            const Z s=next/k;
            for (Z i=2; i<=3 && 2*i<=s; ++i) {
                const Z j=s-i;
                // Any later insertion in these tiles is handled by correct().
                require((j+1)*k <= next-k, "bad tile bounds");
                if (low[i-2].empty()) low[i-2]=load(f,i);
                const V &x=low[i-2];
                V z=j==i ? x : load(f,j);
                for (Z h=0; h<2*k; ++h) z[h]=mul(z[h],x[h]);
                transform(z,true);
                for (Z h=0; h+1<2*k && next+h<wide.size(); ++h) {
                    Z v=z[h];
                    if (i==j) {
                        const Z diagonal = h%2 ? 0 : f[i*k+h/2];
                        require(v>=diagonal && (v-diagonal)%2==0,"diagonal check");
                        v=(v-diagonal)/2;
                    }
                    require(W(wide[next+h])+v<P,"coefficient overflow");
                    wide[next+h]+=v;
                }
            }
            next+=k;
        }
    }
};

// Counts unordered pairs of distinct positions with smaller value below cut.
static Z direct(const V &f, Z t, Z cut) {
    const Z stop=std::min(cut,(t+1)/2);
    Z s=0;
    for (Z j=0; j<stop; ++j) s+=f[j]*f[t-j];
    if (t%2==0 && t/2<cut) {
        const Z v=f[t/2];
        if (v) s+=v*(v-1)/2;
    }
    return s;
}
static void emit(Z x) {
    for (int j=0; j<4; ++j) {
        require(std::putchar(static_cast<int>(x & 255))!=EOF,"output error");
        x >>= 8;
    }
}

struct Online {
    const Z k0;
    V f,wide;
    std::vector<Scale> tiles;
    Z high=0, gap=0, multiplicity=0, distinct=0;
    W energy=0;
    Online(Z n,Z k) : k0(k),f(n+1),wide(n+1) {
        for (; 4*k<=n; k*=2) tiles.emplace_back(k);
    }
    Z answer(Z t) const {
        return direct(f,t,2*k0)+wide[t];
    }
    Z append(Z t) {
        require(t<f.size(), "increase storage");
        distinct+=(f[t]==0);
        energy+=2*f[t]+1;
        // Each ordered convolution coefficient is at most the energy.
        require(energy<P, "increase field size");
        if (t<=high) for (auto &b:tiles) b.correct(t,high,f,wide);
        multiplicity=std::max(multiplicity,++f[t]);
        high=std::max(high,t);
        gap=std::max(gap,high-t);
        for (auto &b:tiles) b.fill(f,wide,high);
        return answer(t);
    }
};

static void self_test() {
    // Compare all queried coefficients after jumps and arbitrary backfills.
    for (Z k: {2,4,8,16}) {
        Online run(255,k);
        Z state=7919;
        for (Z i=1; i<=1400; ++i) {
            state=static_cast<Z>(W(state)*48271%2147483647);
            const Z cap=std::min<Z>(256,4+i/3);
            const Z t=i%7 ? state%cap : (i/13)%cap;
            run.append(t);
            for (Z h=0; h<=run.high; ++h)
                require(run.answer(h)==direct(run.f,h,256),"adversarial test failed");
        }
    }
    std::cerr<<"Adversarial update tests passed\n";
}

int main(int argc, char **argv) {
    if (argc==2 && std::string(argv[1])=="--test") {
        self_test();
        return 0;
    }
    const W count=argc>1?std::stoull(argv[1]):100000000;
    const W tile=argc>2?std::stoull(argv[2]):8192;
    require(100<=count && count<=100000000 && tile>=2 && tile<=262144 &&
            (tile & (tile-1))==0, "arguments out of range");
    const Z n=count;
    Online run(n,static_cast<Z>(tile));
    Z t=0;
    for (Z step=1; step<=n; ++step) {
        require(t!=5 && t!=9, "found a 5 or a 9");
        const Z next=run.append(t);
        emit(t);
        if (step==40000 || step%1000000==0 || step==n) {
            std::cerr<<"N "<<step<<" high "<<run.high<<" lag "<<run.gap
                     <<" multiplicity "<<run.multiplicity<<" distinct "<<run.distinct
                     <<" energy "<<run.energy<<" last "<<t<<std::endl;
        }
        if (step<=40000 || step%16381==0)
            require(next==direct(run.f,t,n+1),"direct comparison failed");
        t=next;
    }
    require(std::fflush(stdout)==0, "output flush");
}
