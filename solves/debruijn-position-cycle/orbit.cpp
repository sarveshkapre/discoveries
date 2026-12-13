// C++17. Verify the position orbit directly, without a seen-window bitmap.
// No assumption about injectivity is used. The proof is in FirstReturn.lean.
#include <algorithm>
#include <atomic>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace {
using u64 = std::uint64_t;
using u32 = std::uint32_t;

template<class F>
bool cycle(u64 n, u32 boundary, unsigned threads, const F& f) {
    if (!n || n > (u64{1} << 32) || !boundary || boundary > n || boundary > 65536 ||
        !threads || threads > 64) return false;
    std::vector<u32> next(boundary);
    std::vector<u64> distance(boundary);
    std::atomic<u32> index{0};
    std::atomic<u64> visits{0};
    // In a single cycle these segments partition the n directed edges.
    // Even an invalid map costs at most n + 4096*threads evaluations.
    auto take = [&] {
        for (;;) {
            const u32 start = index.fetch_add(1, std::memory_order_relaxed);
            if (start >= boundary) return;
            u32 point = start;
            u64 length = 0;
            do {
                point = f(point);
                ++length;
                auto part = length % 4096;
                if (!part || point < boundary) {
                    if (!part) part = 4096;
                    if (visits.fetch_add(part, std::memory_order_relaxed) + part > n) return;
                }
            } while (point >= boundary);
            next[start] = point;
            distance[start] = length;
        }
    };
    if (threads == 1) take();
    else {
        std::vector<std::thread> workers;
        for (unsigned i=0; i<threads; ++i) workers.emplace_back(take);
        for (auto& worker : workers) worker.join();
    }
    if (visits.load() != n) return false;
    u32 point = 0;
    u64 length = 0;
    for (u32 i=0; i<boundary; ++i) {
        if ((i && !point) || !distance[point]) return false;
        length += distance[point];
        point = next[point];
    }
    return !point && length == n;
}

struct Packed {
    std::vector<unsigned char> bytes;
    unsigned bits;
    u32 mask;
    explicit Packed(unsigned b) : bytes((u64{1} << (b-3)) + 4), bits(b),
        mask(u32((u64{1} << b)-1)) {}
    void wrap() {
        const auto m = bytes.size()-4;
        for (unsigned i=0; i<4; ++i) bytes[m+i]=bytes[i%m];
    }
    u32 operator()(u32 i) const {
        const auto *p = bytes.data() + (i >> 3);
        u64 w = 0;
        for (unsigned j=0; j<5; ++j) w = (w<<8) | p[j];
        return (w >> (40-bits-(i&7))) & mask;
    }
};

unsigned readnum(std::string s) {
    unsigned n=0;
    auto result=std::from_chars(s.data(),s.data()+s.size(),n);
    if (result.ec!=std::errc() || result.ptr!=s.data()+s.size())
        throw std::invalid_argument("expected an unsigned integer");
    return n;
}

bool test() {
    unsigned maps=0;
    for (unsigned n=1; n<=6; ++n) {
        unsigned max=1;
        for (unsigned i=0; i<n; ++i) max*=n;
        for (unsigned key=0; key<max; ++key) {
            ++maps;
            unsigned dest[6];
            auto v=key;
            for (unsigned i=0; i<n; ++i) { dest[i]=v%n; v/=n; }
            bool literal=true;
            unsigned x=0;
            for (unsigned i=1; i<=n; ++i) {
                x=dest[x];
                if ((x==0)!=(i==n)) literal=false;
            }
            for (unsigned b=1; b<=n; ++b)
                if (cycle(n,b,1,[&](u32 y){return dest[y];}) != literal) return false;
        }
    }
    std::cout<<"All boundary sizes on "<<maps<<" functions of sizes 1 through 6 passed.\n";
    for (unsigned n=3; n<=4; ++n) {
        Packed f(n);
        const unsigned size=1U<<n;
        unsigned good=0;
        for (unsigned w=0; w<(1U<<size); ++w) {
            f.bytes[0]=(w>>(size-8))&255;
            if (size==16) f.bytes[1]=w&255;
            f.wrap();
            for (unsigned i=0; i<size; ++i) {
                unsigned value=0;
                for (unsigned j=0; j<n; ++j) value=2*value+((w>>(size-1-(i+j)%size))&1);
                if (f(i)!=value) return false;
            }
            good+=cycle(size,3,1,f);
        }
        if (good!=(n==3?2U:16U)) return false;
        std::cout<<"Order "<<n<<": "<<good<<" out of "<<(1U<<size)<<" words.\n";
    }
    auto full=[](u32 x){return (x+1)%8193;};
    auto stuck=[](u32){return 8000U;};
    auto skips=[](u32 x){return (x+1)%8192;};
    return cycle(8193,2,3,full) && !cycle(8193,2,3,stuck) && !cycle(8193,2,3,skips);
}
}

int main(int argc, char **argv) try {
    if (argc==2 && std::string(argv[1])=="--test") return test()?0:1;
    if (argc!=4) {
        std::cerr<<"usage: orbit ORDER FILE THREADS\n";
        return 2;
    }
    auto b=readnum(argv[1]), threads=readnum(argv[3]);
    if (b<3 || b>32 || threads<1 || threads>64) return 2;
    std::ifstream in(argv[2],std::ios::binary | std::ios::ate);
    const u64 n=u64{1}<<b;
    if (!in || in.tellg()!=std::streamoff(n/8)) return 2;
    Packed f(b);
    if (!in.seekg(0) || !in.read(reinterpret_cast<char*>(f.bytes.data()),n/8) ||
        in.peek()!=EOF || in.bad()) return 2;
    f.wrap();
    if (!cycle(n,std::min<u64>(65536,n),threads,f)) {
        std::cerr<<"Order "<<b<<": failed the first-return test.\n";
        return 1;
    }
    std::cout<<"Order "<<b<<": first return after "<<n<<" positions.\n";
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 2;
}
