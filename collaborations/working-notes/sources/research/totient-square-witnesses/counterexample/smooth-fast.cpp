#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <iostream>
#include <vector>

using U = uint64_t;
using W = unsigned __int128;
constexpr U n = 482254, phi_n = 241126, bound = n*n;
std::vector<U> primes;
U visits = 0;

bool search(U m, U phi, size_t first) {
    ++visits;
    const U d = m+n;
    const U q = static_cast<U>(std::nearbyint(std::fma(double(phi),double(phi),double(phi_n*phi_n))/double(d)));
    if (phi*phi+phi_n*phi_n == q*d && (W(phi)*phi + phi_n*phi_n) % d == 0) {
        std::cout << n << ' ' << m << ' ' << phi << ' ' << visits << std::endl;
        return true;
    }
    for (size_t index=first; index<primes.size(); ++index) {
        U p=primes[index];
        if (m > bound/p) break;
        U mult=m*p, ph=phi*(p-1);
        for (;;) {
            if (search(mult,ph,index+1)) return true;
            if (mult>bound/p) break;
            mult*=p; ph*=p;
        }
    }
    return false;
}
int main(int argc,char**argv) {
    if (argc!=2) return 2;
    int limit=std::atoi(argv[1]);
    std::vector<bool> composite(limit+1);
    for (int p=2;p<=limit;++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (int k=p*p;k<=limit;k+=p) composite[k]=true;
    }
    if (!search(1,1,0)) std::cout << "exhausted " << visits << std::endl;
}
