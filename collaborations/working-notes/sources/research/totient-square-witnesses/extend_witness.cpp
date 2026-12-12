#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

uint64_t totient(uint64_t n) {
    uint64_t result = n;
    for (uint64_t p = 2; uint64_t(p)*p <= n; ++p) {
        if (n % p) continue;
        result -= result / p;
        do { n /= p; } while (n % p == 0);
    }
    if (n > 1) result -= result / n;
    return result;
}
int main(int argc, char **argv) {
    if (argc != 4 && argc != 5) return 2;
    std::ifstream initial(argv[1]);
    if (!initial) return 3;
    const uint64_t cap = std::stoul(argv[2]);
    std::vector<std::pair<uint64_t,uint64_t>> pending;
    uint64_t n, m;
    while (initial >> n >> m) if (m == 0) {
        uint64_t f = totient(n);
        pending.emplace_back(n, f*f);
    }
    std::vector<uint64_t> primes;
    for (uint64_t i=2; uint64_t(i)*i <= cap; ++i)
        if (totient(i)==i-1) primes.push_back(i);
    std::ofstream out(argv[3]);
    const uint64_t start = argc == 5 ? std::stoul(argv[4]) : 1000001;
    for (uint64_t lo=start; lo<=cap && !pending.empty();) {
        const uint64_t hi=lo+std::min<uint64_t>(cap-lo,999999);
        std::vector<uint64_t> phi(hi-lo+1), rest(hi-lo+1);
        std::iota(rest.begin(),rest.end(),lo); phi=rest;
        for (uint64_t p: primes) {
            if (uint64_t(p)*p>hi) break;
            for (uint64_t j=((lo+p-1)/p)*p; j<=hi; j+=p) {
                uint64_t ix=j-lo;
                phi[ix]-=phi[ix]/p;
                do {rest[ix]/=p;} while(rest[ix]%p==0);
            }
        }
        for (uint64_t i=0;i<phi.size();++i)
            if (rest[i]>1) phi[i]-=phi[i]/rest[i];
        pending.erase(std::remove_if(pending.begin(),pending.end(),[&](const auto& seed) {
            const auto [k,a]=seed;
            for (uint64_t j=lo;j<=hi;++j) {
                uint64_t f=phi[j-lo];
                if ((static_cast<unsigned __int128>(f)*f+a)%(j+k)==0) {
                    out << k << ' ' << j << '\n';
                    return true;
                }
            }
            return false;
        }),pending.end());
        out.flush(); lo=hi+1;
    }
    for (const auto& seed:pending) out << seed.first << " 0\n";
}
