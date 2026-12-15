// Independent enumeration for the 35 labelled counts in the July table.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

using Mask = std::uint32_t;
using Count = std::uint64_t;

Mask edge(int a, int b) {
    if (a > b) std::swap(a, b);
    return Mask{1} << (b * (b - 1) / 2 + a);
}

Mask complete(int n) {
    return (Mask{1} << (n * (n - 1) / 2)) - 1;
}

// Every cycle has a unique minimum vertex and two directions from it.
std::vector<Mask> cycles(int n, int length) {
    std::vector<Mask> result;
    std::vector<int> path;
    auto visit = [&](auto&& self, int used) -> void {
        if (int(path.size()) == length) {
            if (path[1] > path.back()) return;
            Mask mask = edge(path.front(), path.back());
            for (int i = 1; i < length; ++i) mask |= edge(path[i - 1], path[i]);
            result.push_back(mask);
            return;
        }
        for (int v = path.front() + 1; v < n; ++v) {
            if (used & (1 << v)) continue;
            path.push_back(v);
            self(self, used | (1 << v));
            path.pop_back();
        }
    };
    for (int v = 0; v < n; ++v) {
        path = {v};
        visit(visit, 1 << v);
    }
    return result;
}

// Close the set of forbidden masks upwards, one edge at a time.
std::vector<bool> avoiding(int n, int length) {
    Mask all = complete(n);
    std::vector<bool> ok(all + 1, true);
    for (Mask cycle : cycles(n, length)) ok[cycle] = false;
    for (Mask bit = 1; bit <= all; bit <<= 1)
        for (Mask block = 0; block <= all; block += 2 * bit)
            for (Mask i = block; i < block + bit; ++i)
                if (!ok[i]) ok[i + bit] = false;
    return ok;
}

// Representatives and orbit sizes under all vertex permutations, for n <= 7.
std::map<Mask, Count> graphOrbits(int n) {
    std::vector<int> order(n);
    std::iota(order.begin(), order.end(), 0);
    std::vector<std::vector<Mask>> relabelings;
    do {
        std::vector<Mask> images;
        for (int b = 1; b < n; ++b)
            for (int a = 0; a < b; ++a)
                images.push_back(edge(order[a], order[b]));
        relabelings.push_back(images);
    } while (std::next_permutation(order.begin(), order.end()));

    std::vector<bool> visited(complete(n) + 1);
    std::map<Mask, Count> reps;
    for (Mask g = 0; g < visited.size(); ++g) {
        if (visited[g]) continue;
        std::vector<int> active;
        for (int i = 0; i < n * (n - 1) / 2; ++i)
            if (g & (Mask{1} << i)) active.push_back(i);
        Count size = 0;
        for (const auto& images : relabelings) {
            Mask image = 0;
            for (int i : active) image |= images[i];
            if (!visited[image]) {
                visited[image] = true;
                ++size;
            }
        }
        reps[g] = size;
    }
    return reps;
}

Count countSmall(int n, int k, const std::map<Mask, Count>& reps,
                 const std::vector<bool>& ok) {
    Count count = 0;
    for (const auto& [red, labels] : reps) {
        if (!ok[red]) continue;
        Mask remaining = complete(n) ^ red;
        if (k == 2) {
            if (ok[remaining]) count += labels;
        } else {
            // Blue ranges over every subgraph of the available edges.
            for (Mask blue = remaining; ; blue = (blue - 1) & remaining) {
                if (ok[blue] && ok[remaining ^ blue]) count += labels;
                if (!blue) break;
            }
        }
    }
    return count;
}

Count extendToEight(int length, const std::map<Mask, Count>& baseReps) {
    const auto allCycles = cycles(8, length);
    const auto ok = avoiding(7, length);
    const Mask oldEdges = complete(7);
    const Mask newEdges = complete(8) ^ oldEdges;
    Count count = 0;
    for (const auto& [red, labels] : baseReps) {
        const Mask blue = oldEdges ^ red;
        if (!ok[red] || !ok[blue]) continue;
        std::vector<bool> redPair(128), bluePair(128);
        for (Mask cycle : allCycles) {
            const Mask oldPart = cycle & oldEdges;
            const Mask pair = (cycle & newEdges) >> 21;
            if (!pair) continue;
            if ((oldPart & red) == oldPart) redPair[pair] = true;
            if ((oldPart & blue) == oldPart) bluePair[pair] = true;
        }
        // At vertex 7 a new cycle closes exactly when both incident edges
        // complete a monochromatic path in the original seven vertices.
        for (Mask bit = 1; bit < 128; bit <<= 1) {
            for (Mask s = 0; s < 128; ++s) {
                if (s & bit) continue;
                if (redPair[s]) redPair[s | bit] = true;
                if (bluePair[s]) bluePair[s | bit] = true;
            }
        }
        for (Mask s = 0; s < 128; ++s)
            if (!redPair[s] && !bluePair[127 ^ s]) count += labels;
    }
    return count;
}

int main() {
    for (int n = 1; n <= 7; ++n) {
        const auto reps = graphOrbits(n);
        Count labelled = 0;
        for (const auto& entry : reps) labelled += entry.second;
        if (labelled != Count(complete(n)) + 1) return 1;
        for (int length : {4, 6, 8}) {
            const auto ok = avoiding(n, length);
            for (int k : {2, 3}) {
                if ((length == 4 && k == 2 && n == 7) ||
                    (length == 6 && k == 3 && n == 7) ||
                    (length == 8 && k == 3)) continue;
                std::cout << n << ' ' << k << ' ' << length << ' '
                          << countSmall(n, k, reps, ok) << '\n';
            }
        }
        if (n == 7) for (int length : {6, 8})
            std::cout << 8 << ' ' << 2 << ' ' << length << ' '
                      << extendToEight(length, reps) << '\n';
    }
}
