// Independent implementation of the local column recurrence.
// Does not import or invoke the authors' C++ implementation.
// Uses unsigned 128-bit arithmetic: at degree d<=14 every coefficient is
// bounded by 9^(2d)<2^89. No exchange of rows y,z is used in the state key.
// Input: case_id, followed by nine triples of symbol multiplicities.
// Output: case_id, and coefficients in lexicographic (A,B12,B13,B23) order.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using Integer = unsigned __int128;
using Polynomial = std::unordered_map<unsigned, Integer>;
std::unordered_map<std::string, Polynomial> cache;

std::string decimal(Integer v) {
    if (!v) return "0";
    std::string s;
    while (v) { s += char('0' + v % 10); v /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
}

const Polynomial& count(std::string key) {
    std::sort(key.begin(), key.end());
    auto hit = cache.find(key);
    if (hit != cache.end()) return hit->second;
    std::array<int,9> a{}, b{}, c{};
    int degree = 0, pivot = -1;
    for (int i=0; i<9; ++i) {
        unsigned v = static_cast<unsigned char>(key[i]);
        a[i] = v / 25; b[i] = (v / 5) % 5; c[i] = v % 5;
        degree += a[i];
        if (a[i] && (pivot < 0 || a[i] > a[pivot])) pivot = i;
    }
    Polynomial answer;
    if (!degree) {
        bool empty = true;
        for (int j=0;j<9;++j) empty = empty && !b[j] && !c[j];
        if (empty) answer[0] = 1;
    } else {
        for (int j=0;j<9;++j) if (b[j]) {
            for (int k=0;k<9;++k) if (c[k]) {
                if (pivot!=j && pivot!=k && j!=k) continue;
                std::string child = key;
                child[pivot] -= 25; child[j] -= 5; child[k] -= 1;
                // Four exponent digits, base16; no carries at degree<=14.
                unsigned shift = pivot==j && j==k ? 1 :
                                 pivot==j ? 16 : pivot==k ? 256 : 4096;
                for (const auto& [powers, coefficient] : count(child))
                    answer[powers+shift] += coefficient;
            }
        }
    }
    return cache.emplace(std::move(key), std::move(answer)).first->second;
}

int main() {
    int id;
    while (std::cin >> id) {
        std::string key(9, '\0');
        int degree=0;
        for (int j=0;j<9;++j) {
            int a,b,c; if (!(std::cin>>a>>b>>c)) return 2;
            if(a<0||a>4||b<0||b>4||c<0||c>4) return 2;
            degree+=a; key[j]=char(25*a+5*b+c);
        }
        if(degree>14) return 3;
        const auto& poly=count(key);
        std::cout<<id;
        for(int a=0;a<=degree;++a)
            for(int b=0;b<=degree-a;++b)
                for(int c=0;c<=degree-a-b;++c) {
                    int d=degree-a-b-c;
                    auto it=poly.find(a+16*b+256*c+4096*d);
                    std::cout<<' '<<decimal(it==poly.end()?0:it->second);
                }
        std::cout<<'\n';
    }
    std::cerr<<"memoized_states "<<cache.size()<<'\n';
}
