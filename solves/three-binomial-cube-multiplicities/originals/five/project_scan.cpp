// Reuse the published two-cube proof test. Generate each support from its common vertex.
#define main span64_command
#include "../overlap64/two_cubes.cpp"
#undef main
#include <cstdint>
#include <numeric>

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const int lo = std::stoi(argv[1]), hi = std::stoi(argv[2]);
    if (lo < 4 || hi < lo || hi > (p-1)/3) return 2;
    inv[1] = 1;
    for (int i=2; i<p; ++i) inv[i] = p-(p/i)*inv[p%i]%p;
    // Translate the common input exponent to zero. The remote edge is ordered
    // low to high, as are the two other endpoints of the incident arms.
    std::vector<uint64_t> counts(hi+1);
    for (int a=-hi; a<=hi; ++a) {
        if (!a) continue;
        for (int b=a+1; b<=hi; ++b) {
            if (!b) continue;
            int left=std::min(0,a), right=std::max(0,b);
            if (right-left>hi) continue;
            for (int c=right-hi; c<=left+hi; ++c) {
                if (!c || c==a || c==b) continue;
                for (int d=c+1; d<=std::min(left,c)+hi; ++d) {
                    if (!d || d==a || d==b) continue;
                    int span=std::max(right,d)-std::min(left,c);
                    if (span<lo) continue;
                    int m=std::min(left,c);
                    // All nodes supplied to the published test are nonnegative.
                    if (classification(Arm(std::min(0,a)-m,std::max(0,a)-m),
                                       Arm(std::min(0,b)-m,std::max(0,b)-m),Arm(c-m,d-m))) {
                        std::cerr<<"unresolved "<<a<<" "<<b<<" "<<c<<" "<<d<<"\n";return 1;
                    }
                    ++counts[span];
                }
            }
        }
    }
    for (int s=lo;s<=hi;++s) {
        const uint64_t expected=5ULL*(s-1)*(s-2)*(s-3);
        if (s<4 || counts[s]!=expected) return 2;
        std::cout<<s<<" "<<counts[s]<<"\n";
    }
}
