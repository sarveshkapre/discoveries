// Independent offline check. Read a little-endian unsigned 32-bit sequence.
// No online tiles or prediction of the growth rate are used in this file.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>

using U = std::uint32_t;
using B = std::uint8_t;
using W = std::uint64_t;
using Array = std::vector<U>;
constexpr W prime = 3221225473ULL; // 3 * 2^30 + 1

static void check(bool x, const char *what) {
    if (!x) throw std::runtime_error(what);
}
static U product(W x, W y) { return static_cast<U>(x*y%prime); }
static U plusmod(W x, W y) { return static_cast<U>(x+y<prime ? x+y : x+y-prime); }
static U minusmod(W x, W y) { return static_cast<U>(x<y ? x+prime-y : x-y); }
static U power(U a, W n) {
    if (n==0) return 1;
    U z=power(product(a,a),n/2);
    return n%2 ? product(a,z) : z;
}

// DIF forward transform followed by DIT inverse. Both use bit-reversed
// spectral order, so the intermediate permutation is unnecessary.
static void square(Array &a) {
    const U n=static_cast<U>(a.size());
    check(n>=2 && (n&(n-1))==0 && (prime-1)%n==0,"transform length");
    for (U d=2; W(d)*d<=prime; ++d) check(prime%d!=0,"field");
    check(power(5,(prime-1)/2)==prime-1,"order of 5");
    for (int pass=0; pass!=2; ++pass) {
        for (U h=pass?1:n/2; 0<h && h<n; h=pass?h*2:h/2) {
            U w=power(5,(prime-1)/(2*h));
            if (pass) w=power(w,prime-2);
            Array step(h,1);
            for (U j=1; j<h; ++j) step[j]=product(step[j-1],w);
            for (U k=0; k<n; k+=2*h) {
                for (U j=0; j<h; ++j) {
                    const U x=a[k+j], y=a[k+h+j], v=step[j];
                    if (pass==0) {
                        a[k+j]=plusmod(x,y);
                        a[k+h+j]=product(minusmod(x,y),v);
                    } else {
                        const U z=product(v,y);
                        a[k+j]=plusmod(x,z);
                        a[k+h+j]=minusmod(x,z);
                    }
                }
            }
        }
        if (pass==0) for (U &x:a) x=product(x,x);
    }
    const U scale=power(n,prime-2);
    for (U &x:a) x=product(x,scale);
}

static Array read_terms() {
    Array terms;
    terms.reserve(100000000);
    unsigned char b[4];
    while (true) {
        auto n=std::fread(b,1,4,stdin);
        if (n==0) break;
        check(n==4 && terms.size()<100000000,"truncated or oversized input");
        U x=U(b[0])+(U(b[1])<<8)+(U(b[2])<<16)+(U(b[3])<<24);
        check(x<=100000000 && x!=5 && x!=9,"term outside the claimed range");
        terms.push_back(x);
    }
    check(!std::ferror(stdin) && terms.size()>=100,"input error");
    check(terms[0]==0 && terms[1]==0 && terms[2]==1,"initial terms");
    return terms;
}

// With --bands, also find the greatest lower barrier for each right endpoint.
static void barriers(const Array &H, U m, U next) {
    std::cout<<"next "<<next<<"\n";
    for (U h:{10,11,12,13,14,15,16,17,18,19}) {
        const U right=m*h/10;
        U r=std::min(next,right), trials=0;
        for (U x=right; x>=r && x>0; --x) {
            if (H[x]+2<r) { r=H[x]+2; ++trials; }
        }
        check(r>=1 && r<=right && next>=r,"barrier base");
        U t=r;
        while (t<=2*m && H[t]+2>=r) ++t;
        check(t>right, "barrier replay");
        std::cout<<"tenths "<<h<<" through "<<right<<" floor "<<r
                 <<" drops "<<trials<<" extends "<<t-1<<" first count "
                 <<(t<=2*m ? H[t] : 0)<<"\n";
    }
    std::cout<<std::flush;
}

int main(int argc, char **argv) {
    const bool bands=argc==2 && std::string(argv[1])=="--bands";
    check(bands || argc==1,"arguments");
    const Array seq=read_terms();
    const U N=static_cast<U>(seq.size());
    const U m=*std::max_element(seq.begin(),seq.end());
    std::vector<B> f(m+1,0), tail(m+1,0);
    W energy=0, support=0;
    for (U x:seq) {
        check(f[x]<255,"frequency limit");
        support+=(x>0 && f[x]==0);
        energy+=2*U(f[x])+1;
        ++f[x];
    }
    check(energy<prime && f[0]==2 && f[1]==1,"input limits");
    U length=1;
    while (length<=2*m) length*=2;
    Array H(length);
    std::copy(f.begin(),f.end(),H.begin());
    square(H);
    W sum=0;
    for (U j=0; j<length; ++j) {
        if (j>2*m) { check(H[j]==0,"unexpected tail coefficient"); continue; }
        const U diag=(j%2==0)?U(f[j/2]):0;
        check(H[j]<=energy && H[j]>=diag && (H[j]-diag)%2==0,"convolution bound");
        H[j]=(H[j]-diag)/2;
        sum+=H[j];
    }
    check(sum==W(N)*(N-1)/2,"total pairs");
    U first=6;
    while (first<=2*m && H[first]>=8) ++first;
    std::cout<<"prefix "<<N<<" high "<<m<<" positive support "<<support
             <<" squared frequency sum "<<energy<<"\n";
    std::cout<<"guard [6,"<<first-1<<"] first uncovered "<<first
             <<" old pairs "<<(first<=2*m?H[first]:0)<<std::endl;

    if (bands) barriers(H,m,H[seq.back()]);
    U lo=m+1, short_cases=0, overlap_cases=0, max_overlap=0;
    W checks=0;
    // At i the tail has exactly the positions strictly after i.
    for (U i=N; i!=0;) {
        --i;
        const U t=seq[i];
        if (i+1<N) {
            U answer=H[t];
            if (lo<=t) {
                if (lo>t/2) {
                    // Every pair lost has a unique future endpoint.
                    U lost=0;
                    for (U u=0; u<=t-lo; ++u)
                        lost+=U(f[u])*U(tail[t-u]);
                    check(lost<=answer,"invalid loss");
                    answer-=lost;
                    ++overlap_cases;
                    max_overlap=std::max(max_overlap,t-lo);
                } else {
                    // Complete recomputation on the short exceptional prefixes.
                    U ordered=0;
                    for (U u=0; u<=t; ++u)
                        ordered+=U(f[u]-tail[u])*U(f[t-u]-tail[t-u]);
                    const U diag=(t%2==0)?U(f[t/2]-tail[t/2]):0;
                    check(ordered>=diag && (ordered-diag)%2==0,"prefix diagonal");
                    answer=(ordered-diag)/2;
                    ++short_cases;
                }
            }
            check(answer==seq[i+1],"recurrence mismatch");
            ++checks;
        }
        ++tail[t];
        lo=std::min(lo,t);
    }
    check(tail==f && checks==N-1,"incomplete reverse check");
    std::cout<<"verified "<<checks<<" transitions, direct "<<short_cases
             <<", subtracted "<<overlap_cases<<", largest overlap "<<max_overlap<<"\n";
}
