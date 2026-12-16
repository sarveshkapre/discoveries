#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <utility>
#include <vector>
using namespace std;
static const int NV = 25;
struct Edge {
  int u, v, base, dir;
};
struct Mask300 {
  uint64_t w[5]{};
};
inline void setb(Mask300 &m, int e) { m.w[e >> 6] |= 1ULL << (e & 63); }
inline bool overlap(const Mask300 &a, const Mask300 &b) {
  for (int i = 0; i < 5; i++)
    if (a.w[i] & b.w[i])
      return true;
  return false;
}
struct Mask100 {
  uint64_t w[2]{};
};
inline void set100(Mask100 &m, int i) { m.w[i >> 6] |= 1ULL << (i & 63); }
inline Mask100 OR(Mask100 a, const Mask100 &b) {
  a.w[0] |= b.w[0];
  a.w[1] |= b.w[1];
  return a;
}
int inv5(int a) {
  for (int b = 1; b < 5; b++)
    if (a * b % 5 == 1)
      return b;
  return -1;
}
int dirfn(int u, int v) {
  int x1 = u / 5, y1 = u % 5, x2 = v / 5, y2 = v % 5, dx = (x2 - x1 + 5) % 5,
      dy = (y2 - y1 + 5) % 5;
  return dx == 0 ? 5 : dy * inv5(dx) % 5;
}
int basefn(int d) { return d == 0 || d == 5 ? 0 : d; }
vector<Edge> E;
int eid[25][25], zeroIndex[300], rescueEdge;
uint64_t zconf[100][2];
struct Pat {
  int target;
  array<int, 5> edges;
  Mask300 mask;
  vector<int> allow, contrib[5];
  Mask100 zmask;
};
vector<Pat> P[5];
vector<array<int, 5>> linesOf(int a) {
  vector<array<int, 5>> ls(5);
  for (int b = 0; b < 5; b++)
    for (int x = 0; x < 5; x++)
      ls[b][x] = 5 * x + ((a * x + b) % 5);
  return ls;
}
void initEdges() {
  memset(eid, -1, sizeof(eid));
  memset(zeroIndex, -1, sizeof(zeroIndex));
  for (int u = 0; u < 25; u++)
    for (int v = u + 1; v < 25; v++) {
      int d = dirfn(u, v), b = basefn(d), id = E.size();
      E.push_back({u, v, b, d});
      eid[u][v] = eid[v][u] = id;
    }
  int z = 0;
  for (int i = 0; i < (int)E.size(); i++)
    if (E[i].base == 0)
      zeroIndex[i] = z++;
  if (z != 100)
    exit(2);
  rescueEdge = eid[0][6];
  if (E[rescueEdge].base != 1)
    exit(3);
}
bool containsRescue(const int S[6]) {
  bool a = false, b = false;
  for (int i = 0; i < 6; i++) {
    a |= S[i] == E[rescueEdge].u;
    b |= S[i] == E[rescueEdge].v;
  }
  return a && b;
}
void initConflicts() {
  // Record exact-two colour-0 edge sets among K6s not containing the rescue
  // edge.
  for (int a = 0; a < 20; a++)
    for (int b = a + 1; b < 21; b++)
      for (int c = b + 1; c < 22; c++)
        for (int d = c + 1; d < 23; d++)
          for (int e = d + 1; e < 24; e++)
            for (int f = e + 1; f < 25; f++) {
              int S[6] = {a, b, c, d, e, f};
              if (containsRescue(S))
                continue;
              vector<int> z;
              for (int i = 0; i < 6; i++)
                for (int j = i + 1; j < 6; j++) {
                  int id = eid[S[i]][S[j]];
                  if (E[id].base == 0)
                    z.push_back(zeroIndex[id]);
                }
              if (z.size() == 2) {
                int x = z[0], y = z[1];
                zconf[x][y >> 6] |= 1ULL << (y & 63);
                zconf[y][x >> 6] |= 1ULL << (x & 63);
              }
            }
  // Verify sufficiency: every K6 not containing rescue has a recorded pair.
  long long checked = 0;
  for (int a = 0; a < 20; a++)
    for (int b = a + 1; b < 21; b++)
      for (int c = b + 1; c < 22; c++)
        for (int d = c + 1; d < 23; d++)
          for (int e = d + 1; e < 24; e++)
            for (int f = e + 1; f < 25; f++) {
              int S[6] = {a, b, c, d, e, f};
              if (containsRescue(S))
                continue;
              checked++;
              vector<int> z;
              for (int i = 0; i < 6; i++)
                for (int j = i + 1; j < 6; j++) {
                  int id = eid[S[i]][S[j]];
                  if (E[id].base == 0)
                    z.push_back(zeroIndex[id]);
                }
              bool ok = false;
              for (int i = 0; i < (int)z.size(); i++)
                for (int j = i + 1; j < (int)z.size(); j++)
                  if (zconf[z[i]][z[j] >> 6] >> (z[j] & 63) & 1ULL)
                    ok = true;
              if (!ok) {
                cerr << "relative conflict coverage failed\n";
                exit(4);
              }
            }
  cerr << "relative colour-0 conflict coverage checked " << checked << " K6s\n";
}
bool zgood(const Mask100 &m) {
  for (int block = 0; block < 2; block++) {
    uint64_t x = m.w[block];
    while (x) {
      int bit = __builtin_ctzll(x), i = 64 * block + bit;
      x &= x - 1;
      if (i < 100 && ((zconf[i][0] & m.w[0]) || (zconf[i][1] & m.w[1])))
        return false;
    }
  }
  return true;
}
void genPatterns(int a) {
  auto ls = linesOf(a);
  map<array<int, 5>, Pat> seen;
  for (int li = 0; li < 5; li++)
    for (int mj = 0; mj < 5; mj++)
      if (li != mj) {
        auto L = ls[li], M = ls[mj];
        for (int ii = 0; ii < 5; ii++)
          for (int jj = ii + 1; jj < 5; jj++) {
            int u = L[ii], v = L[jj];
            for (int bits = 0; bits < 32; bits++) {
              array<int, 5> es;
              for (int k = 0; k < 5; k++) {
                int q = (bits >> k & 1) ? u : v;
                es[k] = eid[q][M[k]];
              }
              sort(es.begin(), es.end());
              if (binary_search(es.begin(), es.end(), rescueEdge) ||
                  seen.count(es))
                continue;
              Pat p{};
              p.target = a;
              p.edges = es;
              for (int id : es) {
                setb(p.mask, id);
                p.contrib[E[id].base].push_back(id);
                if (E[id].base == 0)
                  set100(p.zmask, zeroIndex[id]);
              }
              bool full = bits == 0 || bits == 31;
              if (full) {
                int center = bits == 0 ? v : u;
                for (int w : L)
                  if (w != center)
                    p.allow.push_back(eid[center][w]);
              } else
                p.allow.push_back(eid[u][v]);
              sort(p.allow.begin(), p.allow.end());
              seen.emplace(es, p);
            }
          }
      }
  for (auto &kv : seen) {
    Pat p = move(kv.second);
    if (!zgood(p.zmask))
      continue;
    if (a == 1 && !binary_search(p.allow.begin(), p.allow.end(), rescueEdge))
      continue;
    P[a].push_back(move(p));
  }
  cerr << "target " << a << " rescue-compatible patterns " << P[a].size()
       << " / " << seen.size() << "\n";
}
bool subsetAllow(const vector<int> &x, const vector<int> &allow) {
  for (int e : x)
    if (!binary_search(allow.begin(), allow.end(), e))
      return false;
  return true;
}
bool compat(const Pat &a, const Pat &b) {
  if (overlap(a.mask, b.mask))
    return false;
  if (!subsetAllow(b.contrib[a.target], a.allow))
    return false;
  if (!subsetAllow(a.contrib[b.target], b.allow))
    return false;
  if (!zgood(OR(a.zmask, b.zmask)))
    return false;
  return true;
}
struct Bits {
  vector<uint64_t> w;
  Bits() {}
  Bits(int n) : w((n + 63) / 64) {};
  void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
};
int main() {
  ios::sync_with_stdio(false);
  initEdges();
  initConflicts();
  for (int a = 1; a <= 4; a++)
    genPatterns(a);
  static vector<Bits> adj[5][5];
  for (int a = 1; a <= 4; a++)
    for (int b = a + 1; b <= 4; b++) {
      adj[a][b].assign(P[a].size(), Bits(P[b].size()));
      for (int i = 0; i < (int)P[a].size(); i++)
        for (int j = 0; j < (int)P[b].size(); j++)
          if (compat(P[a][i], P[b][j]))
            adj[a][b][i].set(j);
      long long n = 0;
      for (auto &x : adj[a][b])
        for (auto q : x.w)
          n += __builtin_popcountll(q);
      cerr << "adj " << a << b << "=" << n << "\n";
    }
  unsigned long long triangles = 0, quads = 0;
  for (int i1 = 0; i1 < (int)P[1].size(); i1++)
    for (size_t wb = 0; wb < adj[1][2][i1].w.size(); wb++) {
      uint64_t q2 = adj[1][2][i1].w[wb];
      while (q2) {
        int bb = __builtin_ctzll(q2);
        q2 &= q2 - 1;
        int i2 = wb * 64 + bb;
        if (i2 >= (int)P[2].size())
          continue;
        for (size_t w3 = 0; w3 < adj[1][3][i1].w.size(); w3++) {
          uint64_t q3 = adj[1][3][i1].w[w3] & adj[2][3][i2].w[w3];
          while (q3) {
            int b3 = __builtin_ctzll(q3);
            q3 &= q3 - 1;
            int i3 = w3 * 64 + b3;
            if (i3 >= (int)P[3].size())
              continue;
            triangles++;
            for (size_t w4 = 0; w4 < adj[1][4][i1].w.size(); w4++) {
              uint64_t q4 = adj[1][4][i1].w[w4] & adj[2][4][i2].w[w4] &
                            adj[3][4][i3].w[w4];
              quads += __builtin_popcountll(q4);
            }
          }
        }
      }
    }
  cout << "triangles " << triangles << " quadruples " << quads << "\n";
  if (quads) {
    cerr << "compatible quadruple found; further full verification required\n";
    return 1;
  }
  cout << "PASS: no four exact-five repairs plus one colour-0 rescue edge "
          "exist\n";
  return 0;
}
