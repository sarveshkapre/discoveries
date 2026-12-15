#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

constexpr int bound = 211;
constexpr int modulus = 212;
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

  bool finish_pairs(Mask used) {
    int pair = 0;
    for (size_t i = 0; i < w2_order.size(); ++i) {
      int a = w2_order[i], b = sums[a][weights[2]];
      if (used[a] || used[b]) continue;
      int p = pairs[pair++];
      weights[p] = a;
      used[a] = true;
      used[b] = true;
      if (pair == int(pairs.size())) {
        int next = 0;
        for (auto q : primes) {
          if (q <= bound / 2) continue;
          while (used[next]) ++next;
          weights[q] = next;
          used[next] = true;
        }
        return true;
      }
    }
    return false;
  }

  bool pack(size_t stage, Mask used, int first = 0) {
    if (stage == pending_primes.size()) return finish_pairs(used);
    int offset = (stage == 0) ? random() % modulus : 0;
    for (int i = first; i < modulus; ++i) {
      const int shift = (i + offset) % modulus;
      const auto &shape = shapes[stage][shift];
      if ((shape & used).any()) continue;
      weights[pending_primes[stage]] = shift;
      bool same_shape = stage + 1 < pending_primes.size() &&
                        bound / pending_primes[stage] == bound / pending_primes[stage + 1];
      if (pack(stage + 1, used | shape, same_shape ? i + 1 : 0)) return true;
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
    }
    return pack(0, used);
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
  Mask occupied;
  occupied[0] = true;
  int w2 = std::atoi(argv[2]);
  if (!search.core(0, occupied, w2, w2 + 1)) {
    std::cerr << "Exhausted every witness in descending block-size order. Core assignments tried: "
              << search.core_attempts << ", valid core completions: "
              << search.core_completions << '\n';
    return 1;
  }
  std::cout << "noncyclic=" << search.noncyclic << " core completions=" << search.core_completions << "\n";
  for (int p : search.primes) std::cout << p << ' ' << search.weights[p] << '\n';
}
