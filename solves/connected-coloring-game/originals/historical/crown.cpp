#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <random>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

constexpr int max_vertices = 20;
using Bits = uint32_t;

int count(Bits n) { return __builtin_popcount(n); }
int first(Bits n) { return __builtin_ctz(n); }

struct Graph {
  int size;
  std::array<Bits, max_vertices> adj{};
  Bits vertices() const { return (1u << size) - 1; }
  void toggle(int u, int v) { adj[u] ^= 1u << v; adj[v] ^= 1u << u; }
  bool is_connected() const {
    Bits reached = 1;
    Bits frontier = reached;
    while (frontier) {
      const int v = first(frontier);
      frontier &= frontier - 1;
      const Bits newly_reached = adj[v] & ~reached;
      reached |= newly_reached;
      frontier |= newly_reached;
    }
    return reached == vertices();
  }
  void output() const {
    std::cout << size << " :";
    for (int u = 0; u < size; ++u)
      for (int v = u + 1; v < size; ++v)
        if (adj[u] & (1u << v)) std::cout << " " << u << "-" << v;
    std::cout << "\n" << std::flush;
  }
};

struct Game {
  const Graph &g;
  bool connected;
  int k;
  std::unordered_map<uint64_t, bool> cache;
  std::array<Bits, 7> colors{};
  int limit = 100000;
  int nodes = 0;
  bool overflow = false;

  bool win(Bits played, int used, bool maker) {
    if (++nodes > limit) {
      overflow = true;
      return false;
    }
    const Bits pending = g.vertices() & ~played;
    if (!pending) return true;

    // Normalize the color names by the least vertex in each class.
    std::array<Bits, 7> ordered = colors;
    std::sort(ordered.begin(), ordered.begin() + used,
              [](Bits a, Bits b) { return (a & -a) < (b & -b); });
    uint64_t key = 0;
    for (int i = 0; i < used; ++i)
      for (Bits vs = ordered[i]; vs; vs &= vs - 1)
        key |= uint64_t(i + 1) << (3 * first(vs));
    if (auto pos = cache.find(key); pos != cache.end()) return pos->second;

    std::array<std::pair<int, int>, max_vertices> moves{};
    int n_moves = 0;
    std::array<Bits, max_vertices> available{};
    bool can_block = false;
    for (Bits scan = pending; scan; scan &= scan - 1) {
      const int v = first(scan);
      const Bits adjacent = g.adj[v];
      Bits forbidden = 0;
      for (int i = 0; i < used; ++i)
        if (adjacent & colors[i]) forbidden |= 1u << i;
      if (count(forbidden) == k) {
        cache.emplace(key, false);
        return false;
      }
      const int danger = count(forbidden) + count(adjacent & pending);
      if (danger >= k) can_block = true;
      if (connected && played && !(adjacent & played)) continue;
      moves[n_moves++] = {danger * 2 + count(forbidden), v};
      const auto possible_choices = std::min(k, used + 1);
      available[v] = ((1u << possible_choices) - 1) & ~forbidden;
    }
    if (!can_block) {
      cache.emplace(key, true);
      return true;
    }
    std::sort(moves.begin(), moves.begin() + n_moves, std::greater<>());
    for (int i = 0; i < n_moves; ++i) {
      const int v = moves[i].second;
      const Bits bit = 1u << v;
      for (Bits choices = available[v]; choices; choices &= choices - 1) {
        const int color = first(choices);
        colors[color] |= bit;
        bool result = win(played | bit, used + (color == used), !maker);
        colors[color] &= ~bit;
        if (overflow) return false;
        if (result == maker) {
          cache.emplace(key, maker);
          return maker;
        }
      }
    }
    cache.emplace(key, !maker);
    return !maker;
  }
};

// Return 0 for a certified Alice loss, 1 for a certified Alice win, or -1
// when the exact search exceeded the configured resource limit.
int solve(const Graph &g, bool connected, int k, int limit = 100000) {
  Game game{g, connected, k, {}, {}, limit};
  bool won = game.win(0, 0, true);
  return game.overflow ? -1 : int(won);
}

Graph hollom() {
  Graph g{7};
  for (auto [u,v] : std::vector<std::pair<int,int>>{
    {0,1},{0,3},{0,4},{0,5},{0,6},{1,3},{1,5},{1,6},
    {2,5},{2,6},{3,4},{3,5},{5,6}
  }) g.toggle(u,v);
  return g;
}

int score(const Graph &g, int k) {
  // Favor candidate graphs where Alice can already win the ordinary game.
  const int ordinary = solve(g, false, k, 50000);
  if (ordinary != 1) return ordinary < 0 ? -2 : -1;

  int loss_count = 0;
  int total_winning_openings = 0;
  for (int c = k + 1; c >= 2; --c) {
    Game game{g, true, c, {}, {}, 50000};
    int winning_openings = 0;
    for (int v = 0; v < g.size; ++v) {
      game.colors[0] = 1u << v;
      if (game.win(1u << v, 1, false)) ++winning_openings;
      if (game.overflow) return -2;
    }
    if (!winning_openings) ++loss_count;
    total_winning_openings += (c >= k ? 5 : 1) * winning_openings;
  }
  if (loss_count == k) return 10000;
  return 1000 - 100 * (k - loss_count) - total_winning_openings;
}

int main(int argc, char **argv) {
  auto control = hollom();
  for (int k : {3,4,5}) std::cerr << "Control " << k << ": "
    << solve(control, false, k) << " " << solve(control, true, k) << "\n";
  if (argc != 5) return 2;
  int n = std::atoi(argv[1]);
  int k = std::atoi(argv[2]);
  int rounds = std::atoi(argv[3]);
  std::mt19937 gen(std::atoi(argv[4]));
  if (n > max_vertices || n < 2*k+1 || k < 2 || k > 5) return 2;
  int maximum = 10000;
  int best = -1;
  auto start = [&] {
    Graph g{n};
    int r = k+1;
    if (2*r+1>n) r=k;
    for (int i=0; i<r; ++i)
      for (int j=0; j<r; ++j)
        if (i!=j) g.toggle(i,r+j);
    int center=2*r;
    for (int j=0; j<center; ++j) g.toggle(center,j);
    for (int i=center+1; i<n; ++i)
      g.toggle(i, gen() % i);
    return g;
  };
  Graph g = start();
  int current = score(g,k);
  for (int j = 0; j < rounds; ++j) {
    if (j && j % 250 == 0) {
      g = start();
      current = score(g,k);
    }
    auto h = g;
    const int u = gen() % n;
    const int v = (u + 1 + gen() % (n - 1)) % n;
    h.toggle(u, v);
    if (!h.is_connected()) continue;
    const int q = score(h,k);
    if (q > best) {
      best = q;
      std::cout << "score " << best << " at round " << j << "\n";
      h.output();
    }
    if (q == maximum) {
      std::cout << "Witness" << '\n';
      h.output();
      return 0;
    }
    if (q >= current || (q >= 0 && gen() % 6 == 0)) {
      g = h;
      current = q;
    }
  }
  return 1;
}
