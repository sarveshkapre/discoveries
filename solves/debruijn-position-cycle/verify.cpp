// Independent checker for a packed cyclic bit sequence, using O(2^n) bits.
// The rolling uniqueness check and the orbit check extract windows separately.
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const unsigned order = std::stoul(argv[1]);
    if (!order || order > 32) return 2;
    const uint64_t size = uint64_t{1} << order;
    const uint32_t mask = size - 1;
    const uint64_t bytes = (size+7)/8;
    std::vector<uint8_t> data(bytes+7);
    std::ifstream input(argv[2],std::ios::binary);
    if (!input.read(reinterpret_cast<char*>(data.data()),bytes) || input.peek()!=EOF)
        return 2;
    for (unsigned k=0;k<7;++k) data[bytes+k]=data[k % bytes];
    const auto bit=[&](uint32_t i) -> uint32_t {
        return (data[i>>3] >> (7-(i&7))) & 1U;
    };
    std::vector<uint8_t> seen(bytes);
    uint32_t word=0;
    for (uint32_t k=0;k<order;++k) word=(word<<1) | bit(k);
    for (uint64_t k=0;k<size;++k) {
        const uint8_t marker=1U << (word&7);
        if (seen[word>>3]&marker) {
            std::cerr<<"Repeated window at position "<<k<<"\n";
            return 1;
        }
        seen[word>>3]|=marker;
        word=((word<<1)&mask) | bit((k+order)&mask);
    }
    const auto window=[&](uint32_t pos) -> uint32_t {
        if (order<3) {
            uint32_t result=0;
            for (unsigned k=0;k<order;++k) result=(result<<1)|bit((pos+k)&mask);
            return result;
        }
        uint64_t raw;
        std::memcpy(&raw,&data[pos>>3],sizeof(raw));
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
        raw=__builtin_bswap64(raw);
#endif
        return (raw << (pos&7)) >> (64-order);
    };
    uint32_t pos=0;
    for (uint64_t visited=1;visited<=size;++visited) {
        pos=window(pos);
        if (pos==0) {
            if (visited!=size) {
                std::cerr<<"Orbit returned after "<<visited<<" of "<<size<<" positions\n";
                return 1;
            }
            std::cout<<"Order "<<order<<": "<<size<<" distinct windows and a full position cycle\n";
            return 0;
        }
    }
    return 1;
}
