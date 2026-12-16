#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Int = unsigned long long;
using Mask = unsigned;

struct Counts {
  int n;
  Mask full;
  std::vector<Int> all;
  std::vector<Int> conn;
  std::vector<std::vector<Int>> formula;

  explicit Counts(int order)
      : n(order), full((1u << order) - 1), all(full + 1), conn(full + 1),
        formula(order + 1, std::vector<Int>(order + 1, 0)) {
    for (int k = 2; k <= n; ++k) {
      Int p = 1;
      for (int j = 0; j < k; ++j) p *= k - 1;
      for (int i = 0; i <= k; ++i) {
        formula[k][i] = p;
        p = (p / (k - 1)) * (k - 2);
      }
    }
    all[0] = 1;
  }

  Int connected(const std::vector<int> &missing) {
    for (Mask s = 1; s <= full; ++s) {
      const int k = __builtin_popcount(s);
      if (k < 2) continue;
      int blocked = 0;
      for (Mask a = s; a; a &= a-1)
        blocked += (s >> missing[__builtin_ctz(a)]) & 1u;
      all[s] = formula[k][blocked];
    }

    for (Mask s = 1; s <= full; ++s) {
      const Mask first = s & -s;
      const Mask other = s ^ first;
      Int p = all[s];
      for (Mask t = (other-1) & other; other && t; t = (t-1) & other)
        {
          const Int term = conn[t | first] * all[other ^ t];
          if (term > p) std::abort();
          p -= term;
        }
      conn[s] = p;
    }
    return conn[full];
  }
};

// The total number of maps on any subset of an order at most 15
// is at most 14^15, smaller than 2^58. Every subtraction removes
// a disjoint class. All products are bounded by their corresponding total.
int main(int argc, char **argv) {
  if (argc != 2) return 2;
  const int n = std::atoi(argv[1]);
  if (n < 3 || n > 15) return 2;
  Counts count(n);
  std::vector<int> p(n);
  while (std::cin >> p[0]) {
    for (int i = 1; i < n; ++i)
      if (!(std::cin >> p[i])) return 2;
    for (int i = 0; i < n; ++i)
      if (p[i] == i || p[i] < 0 || p[i] >= n) return 2;
    std::cout << count.connected(p) << ' ';
    for (int i = 0; i < n; ++i)
      std::cout << p[i] << (i+1==n?'\n':' ');
  }
  return std::cin.eof() && std::cout ? 0 : 2;
}
