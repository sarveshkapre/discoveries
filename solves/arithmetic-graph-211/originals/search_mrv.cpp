#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <string>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

constexpr int bound = 211;
#ifndef COLOR_MODULUS
#define COLOR_MODULUS 212
#endif
constexpr int modulus = COLOR_MODULUS;
constexpr int core_count = 6;
using Mask = std::bitset<modulus>;

struct Search {
  bool noncyclic;
  std::mt19937 random;
  std::vector<int> primes;
  std::vector<int> core_labels[core_count];
  std::array<int, bound + 1> values{};
  std::array<int, bound + 1> weights{};
  int sums[modulus][modulus]{};
  long long core_attempts = 0;
  long long core_completions = 0;
  std::vector<int> pending_primes;
  std::vector<int> pairs;
  std::vector<std::vector<Mask>> shapes;
  std::vector<int> w2_order;
  std::vector<int> orbit_ends;
  long long tail_nodes = 0;

  explicit Search(bool n, unsigned seed)
      : noncyclic(n), random(seed) {
    std::array<int, bound + 1> largest{};
    for (int i = 2; i <= bound; ++i) {
      if (largest[i] != 0) continue;
      primes.push_back(i);
      for (int j = i; j <= bound; j += i) largest[j] = i;
    }
    for (int r = 0; r < core_count; ++r)
      for (int i = 2; i <= bound; ++i)
        if (largest[i] == primes[r]) core_labels[r].push_back(i);
    for (int i = 0; i < modulus; ++i)
      for (int j = 0; j < modulus; ++j)
        sums[i][j] = noncyclic ? 4 * ((i / 4 + j / 4) % 53) + ((i ^ j) & 3)
                               : (i + j) % modulus;
    for (auto p : primes) {
      if (p <= primes.at(core_count - 1)) continue;
      if (bound / p == 2) pairs.push_back(p);
      if (bound / p >= 3) pending_primes.push_back(p);
    }
    shapes.resize(pending_primes.size(), std::vector<Mask>(modulus));
  }

  // Greedy matching is maximum on each path. For cycles, the caller
  // rotates the list to an occupied anchor if there is one before packing.
  bool select_pairs(Mask &used, bool record) {
    size_t done = 0;
    int start = 0;
    for (int end : orbit_ends) {
      for (int i = start; i < end; ++i) {
        int a = w2_order[i], b = sums[a][weights[2]];
        if (used[a] || used[b]) continue;
        if (record) weights[pairs[done]] = a;
        used[a] = true;
        used[b] = true;
        if (++done == pairs.size()) return true;
      }
      start = end;
    }
    return false;
  }

  bool finish(Mask used) {
    if (!select_pairs(used, true)) return false;
    int next = 0;
    for (auto q : primes) {
      if (q <= bound / 2) continue;
      while (used[next]) ++next;
      weights[q] = next;
      used[next] = true;
    }
    return true;
  }

  using Options = std::array<std::vector<int>, 13>;

  bool pack(Mask used, const Options &options, uint16_t remaining) {
    if (remaining == 0) return finish(used);
    ++tail_nodes;

    Options filtered;
    size_t best = options.size(), count = modulus + 1;
    for (size_t i = 0; i < pending_primes.size(); ++i) {
      if (!(remaining & (1 << i))) continue;
      if (i > 0 && (remaining & (1 << (i - 1))) &&
          bound / pending_primes[i] == bound / pending_primes[i - 1]) continue;
      for (int shift : options[i])
        if ((used & shapes[i][shift]).none()) filtered[i].push_back(shift);
      size_t matches = filtered[i].size();
      if (!matches) return false;
      if (matches < count) {
        count = matches;
        best = i;
      }
    }
    size_t last = best + 1;
    while (last < pending_primes.size() &&
           (remaining & (1 << last)) &&
           bound / pending_primes[best] == bound / pending_primes[last]) ++last;
    if (count < last - best) return false;
    for (size_t i = 0; i < count; ++i) {
      int shift = filtered[best][i];
      auto next_used = used | shapes[best][shift];
      auto pair_test = next_used;
      if (!select_pairs(pair_test, false)) continue;
      if (last != best + 1) {
        if (count - i < last - best) break;
        filtered[best + 1].assign(filtered[best].begin() + i + 1, filtered[best].end());
      }
      weights[pending_primes[best]] = shift;
      if (pack(next_used, filtered, remaining & ~(1 << best))) return true;
    }
    return false;
  }

  bool tail(Mask used) {
    ++core_completions;
    if (core_completions % 100000 == 0)
      std::cerr << "Core completions: " << core_completions << '\n';
    for (size_t k = 0; k < pending_primes.size(); ++k) {
      int len = bound / pending_primes[k];
      for (int s = 0; s < modulus; ++s) {
        shapes[k][s].reset();
        for (int i = 1; i <= len; ++i) shapes[k][s][sums[values[i]][s]] = true;
      }
    }
    w2_order.clear();
    orbit_ends.clear();
    Mask seen;
    for (int a = 0; a < modulus; ++a) {
      if (seen[a]) continue;
      int b = a;
      do {
        seen[b] = true;
        w2_order.push_back(b);
        b = sums[b][weights[2]];
      } while (b != a);
    }
    // For a run of available vertices on a cyclic orbit, start immediately
    // after an occupied vertex. This makes the greedy matching exact.
    for (size_t a = 0, b = 0; b < w2_order.size(); a = b) {
      do { ++b; } while (sums[w2_order[b - 1]][weights[2]] != w2_order[a]);
      auto begin = w2_order.begin() + a;
      auto end = w2_order.begin() + b;
      auto anchor = std::find_if(begin, end, [&](int v) { return used[v]; });
      if (anchor != end) std::rotate(begin, anchor, end);
      orbit_ends.push_back(static_cast<int>(b));
    }
    Options options;
    for (size_t i = 0; i < pending_primes.size(); ++i) {
      options[i].resize(modulus);
      std::iota(options[i].begin(), options[i].end(), 0);
      std::shuffle(options[i].begin(), options[i].end(), random);
    }
    return pack(used, options, (1 << pending_primes.size()) - 1);
  }

  bool core(int stage, Mask used, int first = 0, int stop = modulus) {
    if (stage == core_count) return tail(used);
    int p = primes[stage];
    int offset = (stage == 0) ? 0 : random() % modulus;
    for (int i = first; i < stop; ++i) {
      int w = (i + offset) % modulus;
      weights[p] = w;
      auto occupied = used;
      bool valid = true;
      for (int x : core_labels[stage]) {
        int y = sums[values[x / p]][w];
        if (occupied[y]) {
          valid = false;
          break;
        }
        values[x] = y;
        occupied[y] = true;
      }
      ++core_attempts;
      if (valid && core(stage + 1, occupied)) return true;
    }
    return false;
  }
};

int main(int argc, char **argv) {
  if (argc != 4) {
    std::cerr << "usage: search noncyclic w2 seed\n";
    return 2;
  }
  Search search(std::atoi(argv[1]), std::atoi(argv[3]));
  if (modulus != 212 && search.noncyclic) return 2;
  Mask occupied;
  occupied[0] = true;
  int w2 = std::atoi(argv[2]);
  if (!search.core(0, occupied, w2, w2 + 1)) {
    std::cerr << "Exhausted every witness for this representative. Core assignments tried: "
              << search.core_attempts << ", valid core completions: "
              << search.core_completions << ", tail nodes: " << search.tail_nodes << '\n';
    return 1;
  }
  std::cout << "noncyclic=" << search.noncyclic << " core completions=" << search.core_completions << "\n";
  for (int p : search.primes) std::cout << p << ' ' << search.weights[p] << '\n';
}
