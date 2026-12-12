#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using U=uint64_t;
using W=unsigned __int128;
constexpr U n=482254, fn=241126, bound=n*n, start=1000000, cutoff=10000;

bool witness(U m,U f) {
    const U d=m+n;
    const U q=static_cast<U>(std::nearbyint(std::fma(double(f),double(f),double(fn*fn))/double(d)));
    return f*f+fn*fn==q*d && (W(f)*f+fn*fn)%d==0;
}
int main(){
    const U limit=bound/cutoff;
    std::vector<uint32_t> phi(limit+1);
    std::iota(phi.begin(),phi.end(),0);
    for(U p=2;p<=limit;++p){
        if(phi[p]!=p)continue;
        for(U i=p;i<=limit;i+=p)phi[i]-=phi[i]/p;
    }
    U tries=0;
    for(U q=cutoff+1;q<=n;++q){
        if(phi[q]!=q-1)continue;
        const U hi=bound/q;
        // Repeated large prime, including the range with cofactor <= start.
        for(U t=q;t<=hi;t+=q){
            U f=U(phi[t])*q;
            if(witness(t*q,f)){std::cout<<n<<' '<<t*q<<' '<<t<<' '<<q<<std::endl;return 0;}
        }
        if(hi<=start)continue;
        for(U t=start+1;t<=hi;++t){
            if(witness(t*q,U(phi[t])*(q-1)) && t%q!=0){
                std::cout<<n<<' '<<t*q<<' '<<t<<' '<<q<<std::endl;
                return 0;
            }
        }
        tries+=hi-start;
        if((q%15000)<10)std::cout<<"through prime "<<q<<", trials "<<tries<<std::endl;
    }
    std::cout<<"exhausted "<<tries<<std::endl;
}
