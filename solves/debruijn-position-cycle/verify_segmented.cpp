// Check packed window uniqueness, then check the cycle via disjoint paths.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <thread>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    const unsigned order = std::stoul(argv[1]);
    const unsigned workers = std::stoul(argv[3]);
    if (order < 3 || order > 32 || !workers || workers > 64) return 2;
    const uint64_t size = uint64_t{1} << order;
    const auto mask = static_cast<uint32_t>(size - 1);
    const uint64_t bytes = size / 8;
    std::vector<uint8_t> word(bytes + 7);
    std::ifstream input(argv[2], std::ios::binary);
    if (!input.read(reinterpret_cast<char *>(word.data()), bytes) || input.peek() != EOF) return 2;
    for (unsigned i = 0; i < 7; ++i) word[bytes + i] = word[i % bytes];

    const auto window = [&](uint32_t position) -> uint32_t {
        const uint8_t *data = &word[position >> 3];
        uint64_t bits = 0;
        for (unsigned i = 0; i < 5; ++i) bits = (bits << 8) | data[i];
        return (bits >> (40 - order - (position & 7))) & mask;
    };

    {
        std::vector<uint8_t> seen(bytes);
        std::array<uint32_t, 32> batch;
        for (uint64_t start = 0; start < size; start += batch.size()) {
            const uint64_t count = std::min<uint64_t>(batch.size(), size - start);
            for (unsigned i = 0; i < count; ++i) {
                batch[i] = window(start + i);
                __builtin_prefetch(&seen[batch[i] >> 3], 1);
            }
            for (unsigned i = 0; i < count; ++i) {
                const uint32_t value = batch[i];
                uint8_t &byte = seen[value >> 3];
                const uint8_t bit = 1U << (value & 7);
                if (byte & bit) {
                    std::cerr << "Repeated window at position " << start + i << '\n';
                    return 1;
                }
                byte |= bit;
            }
        }
    }
    std::cout << "Checked " << size << " distinct windows" << std::endl;

    const uint32_t boundary = std::min<uint64_t>(1U << 16, size);
    std::atomic<uint32_t> next{0};
    std::vector<uint32_t> successor(boundary);
    std::vector<uint64_t> lengths(boundary);
    std::vector<std::thread> threads;
    for (unsigned i = 0; i < workers; ++i) {
        threads.emplace_back([&] {
            for (;;) {
                const uint32_t start = next.fetch_add(1, std::memory_order_relaxed);
                if (start >= boundary) return;
                uint32_t end = window(start);
                uint64_t length = 1;
                // The permutation has already passed uniqueness. Each
                // path from a boundary point must reach a boundary again.
                while (end >= boundary && length < size) {
                    end = window(end);
                    ++length;
                }
                successor[start] = end;
                lengths[start] = length;
            }
        });
    }
    for (auto &thread : threads) thread.join();

    uint32_t point = 0;
    uint64_t visited = 0;
    for (uint32_t i = 0; i < boundary; ++i) {
        if (point >= boundary || (!point && i)) return 1;
        visited += lengths[point];
        point = successor[point];
    }
    if (point || visited != size) {
        std::cerr << "First return on the boundary accounts for " << visited << " of " << size << " positions\n";
        return 1;
    }
    std::cout << "Order " << order << ": the boundary paths form one cycle of " << visited << " positions\n";
}
