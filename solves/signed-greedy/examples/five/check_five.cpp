// Direct replay through all 206,815,004 chosen terms of the transient.
// Build with c++ -std=c++17 -O3 check_five.cpp -o check_five
// Uses about 104 MB. Indices and values here start at 1.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

#ifdef NDEBUG
#error "Compile with assertions enabled."
#endif

using I = long long;
static_assert(sizeof(I) >= 8);
constexpr I end_value = 413629963;
struct Bits {
    std::vector<std::uint64_t> data = std::vector<std::uint64_t>(end_value / 64 + 1);
    bool has(I x) const {
        return x > 0 && x <= end_value && (data[x / 64] & (1ULL << (x % 64)));
    }
    void insert(I x) {
        assert(x <= end_value);
        if (x > 0) data[x / 64] |= 1ULL << (x % 64);
    }
};

int main() {
    Bits chosen, marked;
    I p = 1, q = 2, r = 3, s = 4, n = 4, top = 0, largest = 1;
    for (I j=1; j<=s; ++j) chosen.insert(j);
    while (s < end_value) {
        const I w = 13*p - 13*q - 17*r + 21*s;
        I x = s+1;
        while (marked.has(x) || w-3*x == x || chosen.has(w-3*x)) ++x;
        const I v = w-3*x;
        chosen.insert(x);
        marked.insert(v);
        if (top < v) top = v;
        ++n;
        if (x-s > largest) {
            largest = x-s;
            if (largest >= 84)
                std::printf("n=%lld a(n)=%lld G=%lld t=%lld X-max(mark)=%lld\n",
                            n,x,largest,r-q,x-top);
        }
        p=q; q=r; r=s; s=x;
    }
    assert(n == 206815004 && s == end_value && s-r == 85159067);
    assert(largest == s-r && r-q == 1 && q-p == 2 && top <= s);
    assert(s + 34 - 13*(s-r) < 1);
    assert((17*(s-r) - 13*(q-p) - 3)%3 == 2);
    std::puts("Tail criterion verified.");
}
