// Decode a tour from a last-exit tree and a small list of exceptions.
// The optional "extract" mode recovers that list from a full tour.
// Packed symbols use two bits per (order-1)-bit vertex in both stages.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using u32 = std::uint32_t;
using u64 = std::uint64_t;
class Vertices {
    std::vector<unsigned char> data;
public:
    explicit Vertices(u64 n) : data((n+3)/4) {}
    void clear(){ std::fill(data.begin(),data.end(),0); }
    unsigned get(u32 v) const { return (data[v>>2] >> (2*(v&3))) & 3; }
    void set(u32 v, unsigned state) {
        unsigned shift = 2*(v&3);
        auto &a = data[v>>2];
        a = (a & ~(3U<<shift)) | (state<<shift);
    }
};
static void require(bool ok, const char *msg) { if (!ok) throw std::runtime_error(msg); }
static u32 build(Vertices &vs, u32 mask, std::mt19937_64 &rnd) {
    const u32 root = u32(rnd()) & mask;
    vs.set(root, 2U | (rnd() & 1U));
    for (u32 v=0; v<=mask; ++v) {
        u32 x=v;
        while (!(vs.get(x)&2)) {
            unsigned b = rnd() & 1U;
            vs.set(x,b);
            x = (2*x+b)&mask;
        }
        for (x=v; !(vs.get(x)&2); ) {
            unsigned b=vs.get(x);
            vs.set(x,2|b);
            x = (2*x+b)&mask;
        }
    }
    return root;
}
struct Departure { u64 position, vertex; };
int main(int argc,char **argv) try {
    if (argc!=6 && argc!=7) {
        std::cerr<<"usage: compact extract|decode ORDER SEED INPUT OUTPUT [TREE INDEX]\n";
        return 2;
    }
    const bool extract=std::string(argv[1])=="extract";
    require(extract || std::string(argv[1])=="decode","invalid mode");
    const auto order=std::stoul(argv[2]);
    require(order>=3 && order<=32,"order must lie between 3 and 32");
    const u64 seed=std::stoull(argv[3]);
    const u64 N=u64{1}<<order;
    const u32 mask=u32((N>>1)-1);
    std::ifstream in(argv[4],std::ios::binary);
    require(bool(in),"cannot read input");
    std::vector<Departure> flips;
    u32 prefix=0;
    if (extract) {
        in.seekg(0,std::ios::end);
        require(in.tellg()==std::streamoff(N/8),"incorrect word length");
        in.seekg(0);
    } else {
        for (;;) {
            in>>std::ws;
            if (in.peek()==EOF) break;
            Departure x;
            require(bool(in>>x.position>>x.vertex) && x.position<N && x.vertex<=mask &&
                    (flips.empty() || flips.back().position<x.position),"bad exception list");
            flips.push_back(x);
        }
    }
    using Stream=std::unique_ptr<FILE,decltype(&std::fclose)>;
    Stream out(std::fopen(argv[5],"wbx"),&std::fclose);
    require(bool(out),"output already exists or cannot be created");
    Vertices vs(N>>1);
    const auto index=argc==6 ? 0 : std::stoul(argv[6]);
    require(index<=2,"expected tree index from 0 to 2");
    std::mt19937_64 rnd(seed);
    u32 root=0;
    for (unsigned j=0; j<=index; ++j) {
        if (j) vs.clear();
        root=build(vs,mask,rnd);
    }
    std::cerr<<"Root "<<root<<'\n';
    unsigned byte=0;
    auto nextBit = [&](u64 i) {
        if (!(i&7)) {
            int c=in.get();
            require(c!=EOF,"incomplete word");
            byte=unsigned(c);
        }
        return (byte>>(7-(i&7)))&1U;
    };
    if (extract) {
        for (u64 i=0;i<order-1;++i) prefix=(prefix<<1)|nextBit(i);
        require(prefix==root,"word and seed have different roots");
    }
    u32 v=root;
    u64 used=0,first=0;
    unsigned packed=0;
    for (u64 i=0;i<N;++i) {
        const unsigned code=vs.get(v);
        const bool fresh=code&2;
        // A fresh vertex stores the preferred *last* bit. After its
        // first departure it stores the one bit left to use.
        unsigned b=(code&1U)^unsigned(fresh);
        if (extract) {
            const u64 j=i+order-1;
            const unsigned target=j<N ? nextBit(j) :
                (prefix>>(order-2-unsigned(j-N)))&1U;
            if (b!=target) {
                require(fresh,"repeated outgoing edge");
                require(std::fprintf(out.get(),"%llu %u\n",(unsigned long long)i,v)>0,"write error");
                b=target; ++used;
            }
        } else {
            if (used<flips.size() && flips[used].position==i) {
                require(fresh && flips[used].vertex==v,"exception is not a first departure here");
                b^=1U; ++used;
            }
            packed=((packed<<1)|(v>>(order-2)))&255U;
            if ((i&7)==7) require(std::fputc(packed,out.get())!=EOF,"write error");
        }
        if (fresh) {vs.set(v,b^1U); ++first;}
        v=(2*v+b)&mask;
    }
    require(v==root && first==N/2,"did not visit all vertices and return to the root");
    require(extract || used==flips.size(),"unused exceptions");
    require(std::fclose(out.release())==0,"close error");
    std::cerr<<first<<" first departures, "<<used<<" exceptions\n";
    // This is a decoder. Always run a separate checker on the final word.
    return 0;
} catch(const std::exception &e) {std::cerr<<e.what()<<'\n';return 1;}
