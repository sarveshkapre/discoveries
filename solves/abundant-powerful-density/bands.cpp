// Fixed-point lower bounds for two disjoint events. Requires 128-bit integers.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
using U=std::uint64_t;
using Z=__uint128_t;
using Law=std::vector<std::pair<unsigned,U>>;
constexpr U Q=U(1)<<60;
constexpr U A=U(1)<<24;
static void require(bool ok) {if(!ok)throw std::runtime_error("invalid bound or input");}
static U mass(U a,U b){return (Z(a)*b)>>60;}
static U ceil_ratio(Z a,Z b){return (a+b-1)/b;}
struct Pair { Law fl,ce; };
static Law read(std::istream& f,unsigned L) {
    unsigned n;require(bool(f>>n) && n>=1 && n<=150);
    Law law(n);
    U sum=0;
    for(auto& [s,w]:law) {
        require(bool(f>>s>>w) && s<=L && w<=Q-sum);
        sum+=w;
    }
    return law;
}
// All probabilities are rounded DOWN. An active prime contributes
// a log shift between 1/p and 1/(p-1).
static void large(Law& out,U p,unsigned L,bool upper){
    U r=U(std::sqrt(double(p))*A);
    const Z target=Z(p)*A*A;
    while(Z(r)*r>target) --r;
    while(Z(r+1)*(r+1)<=target) ++r;
    require(Z(r)*r<=target && Z(r+1)*(r+1)>target);
    const U empty=(Z(Q)*(p-1)*r)/(Z(p)*r+A);
    const U active=(Z(Q)*(r+1+A))/(Z(p)*(r+1)+A);
    require(empty<=Q && active<=Q-empty);
    out[0]={0,empty};
    out[1]={unsigned(upper?ceil_ratio(L,p-1):L/p),active};
}
static U sweep(unsigned L,unsigned B,const std::vector<unsigned>& primes,
               const std::vector<Pair>& laws,bool upper){
    // If w=B-i then the deficit is at least w/L for upper-rounded sums.
    // Each transition goes to the same index or a strictly smaller one.
    std::vector<U> state(B+1);
    state[B]=Q;
    unsigned end=B+1;
    U yes=0,no=0;
    Law large_law(2);
    for(unsigned j=0;j<primes.size();++j){
        const unsigned p=primes[j];
        if(j>=laws.size())large(large_law,p,L,upper);
        const Law& law=j<laws.size()?(upper?laws[j].ce:laws[j].fl):large_law;
        for(unsigned w=0;w<end;++w){
            const U m=state[w];
            if(!m)continue;
            state[w]=0;
            for(const auto& edge:law){
                const unsigned shift=edge.first;
                const U part=mass(m,edge.second);
                if(shift>w)yes+=part;
                else state[w-shift]+=part;
            }
        }
        const unsigned bound=unsigned(ceil_ratio(U(20)*L,p));
        while(end>bound)no+=state[--end];
    }
    // At the final horizon p runs through all primes <= L. Use the
    // uniform estimate up to this point, then sharpen it for the remaining bins.
    U lower=mass(no,Q-(Q>>32));
    for(unsigned w=1;w<end;++w){
        const U fail=std::min(ceil_ratio(Q,3*w),
                              ceil_ratio(Z(243)*Q,Z(1)<<(4*std::min(w,20U))));
        lower+=mass(state[w],Q-fail);
    }
    U total=yes+no;
    for(unsigned w=0;w<end;++w)total+=state[w];
    require(total<=Q && lower<=Q-yes);
    std::cerr<<(upper?"upper shifts":"lower shifts")<<" discarded mass units "
             <<Q-total<<" residual bins "<<end<<'\n';
    return upper?Q-lower:yes;
}
int main(int argc,char **argv) {
    require(argc==2);
    std::ifstream f(argv[1]);
    unsigned L,B,n;
    U scale;
    require(bool(f>>L>>B>>scale>>n) && L%30==0 && L>=300000 && L<=90000000
            && B<L && scale==Q && n==1229);
    std::vector<bool> composite(L+1);
    std::vector<unsigned> primes;
    std::vector<Pair> laws;
    for(unsigned i=2;i<=L;++i)if(!composite[i]){
        if(U(i)*i<=L)for(unsigned j=i*i;j<=L;j+=i)composite[j]=true;
        if(i<=10000){
            unsigned p;require(bool(f>>p) && p==i);
            laws.push_back({read(f,L),read(f,L)});
        }
        primes.push_back(i);
    }
    require(laws.size()==n && !primes.empty() && primes.back()>L/2);
    f>>std::ws;
    require(f.peek()==EOF);
    const U lo=sweep(L,B,primes,laws,false);
    const U hi=sweep(L,B,primes,laws,true);
    require(lo<=hi);
    std::cout<<L<<' '<<B<<' '<<primes.size()<<' '<<lo<<' '<<hi<<' '<<Q<<'\n';
}
