// Finite vertex formulation, orders 28 through 33.
// Exhaustive small host search. Run with assertions active.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <numeric>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Assertions required."
#endif
using namespace std;
#ifndef SIZE
#error "Compile with -DSIZE=14, -DSIZE=15 or -DSIZE=16."
#endif
constexpr int N = SIZE, M = N * (N - 1) / 2;
static_assert(N >= 14 && N <= 16);
using Bits = unsigned __int128;
constexpr Bits bit(int i) { return Bits(1) << i; }
constexpr Bits ALL = bit(M) - 1;
int pop(Bits a) {
    return __builtin_popcountll(uint64_t(a)) + __builtin_popcountll(uint64_t(a >> 64));
}
int fst(Bits a) {
    assert(a);
    return uint64_t(a) ? __builtin_ctzll(uint64_t(a)) : 64 + __builtin_ctzll(uint64_t(a >> 64));
}
#define each(x, m) for (Bits x = (m); x; x &= x - 1)
using Edges = vector<pair<int, int>>;
int id[N][N], lo[M], hi[M];
Bits inc[N];
void init() {
    int j = 0;
    for (int i = 0; i < N; i++)
        for (int k = i + 1; k < N; k++, j++) {
            id[i][k] = id[k][i] = j;
            lo[j] = i;
            hi[j] = k;
            inc[i] |= bit(j);
            inc[k] |= bit(j);
        }
    assert(j == M);
}
Bits edge(int x, int y) {
    assert(x != y);
    return bit(id[x][y]);
}
int ncase, c, lower, upper;
Edges tree, F;
int adj[N], core;
Bits fixedcycle, cross, outer, chords[N], ban, deny[M], extra[M][M], holes, star[M], pairhole[M][M];
long long used, limit;
bool found;

void readcase() {
    cin >> c >> lower >> upper;
    assert(c >= 8 && c <= N && lower >= c && lower <= upper && upper <= M);
    tree.clear();
    F.clear();
    core = 0;
    fill(adj, adj + N, 0);
    fill(deny, deny + M, 0);
    fill(chords, chords + N, 0);
    fill(star, star + M, 0);
    for (int i = 0; i < M; i++) {
        fill(extra[i], extra[i] + M, 0);
        fill(pairhole[i], pairhole[i] + M, 0);
    }
    for (int i = 0; i < N - 1; i++) {
        int x, y;
        cin >> x >> y;
        assert(cin && 0 <= x && x < N && 0 <= y && y < N && x != y);
        tree.emplace_back(x, y);
        adj[x] |= 1 << y;
        adj[y] |= 1 << x;
    }
    for (int i = 0; i < N; i++)
        if (__builtin_popcount(adj[i]) >= 2)
            core |= 1 << i;
    for (auto [x, y] : tree)
        if ((core >> x & 1) && (core >> y & 1))
            F.emplace_back(x, y);
    ban = holes = cross = outer = fixedcycle = 0;
    found = false;
    used = 0;
    for (int i = 0; i < M; i++) {
        if (lo[i] >= c)
            outer |= bit(i);
        else if (hi[i] >= c)
            cross |= bit(i);
        else {
            int d = hi[i] - lo[i];
            d = min(d, c - d);
            if (d == 1)
                fixedcycle |= bit(i);
            else
                chords[d] |= bit(i);
        }
    }
}
bool early = false;

int lengthP;
struct Layout {
    int image[N], joint[2], verticesToCheck;
    Edges maps;
    // Verify the actual representative, irrespective of placement heuristics.
    // Permuting the cycle dihedrally preserves all fixed edges. In the
    // unlayered phase the vertices outside the cycle are interchangeable.
    void check(Bits optional) const {
        int taken = 0;
        for (int a = 0; a < N; a++)
            if (verticesToCheck >> a & 1) {
                int x = image[a];
                assert(x >= 0 && x < N && !(taken >> x & 1));
                taken |= 1 << x;
            }
        Bits required = 0;
        for (auto [a, b] : maps) {
            assert((verticesToCheck >> a & 1) && (verticesToCheck >> b & 1));
            required |= edge(image[a], image[b]);
        }
        assert((required & ~fixedcycle) == optional);
    }
    bool connector;
    vector<vector<int>> paths;
    Edges gaps;
    // Anchor a longest path and use relabeling only at completion.
    void update(int a, int b, int d, Bits dis) {
        if (dis) {
            if (a < 0)
                holes |= dis;
            else if (b < 0)
                star[a] |= dis;
            else
                pairhole[a][b] |= dis, pairhole[b][a] |= dis;
        } else {
            if (a < 0)
                early = true;
            else if (b < 0)
                ban |= bit(a);
            else if (d < 0)
                deny[a] |= bit(b), deny[b] |= bit(a);
            else {
                extra[a][b] |= bit(d);
                extra[b][a] |= bit(d);
                extra[d][a] |= bit(b);
                extra[a][d] |= bit(b);
                extra[d][b] |= bit(a);
                extra[b][d] |= bit(a);
            }
        }
    }
    void collect(int outs) {
        // All non-path edges must be genuinely optional.
        int a[3] = {-1, -1, -1};
        for (int j = 0; j < int(gaps.size()); j++) {
            auto [x, y] = gaps[j];
            a[j] = id[image[x]][image[y]];
            if (fixedcycle & bit(a[j]))
                return;
        }
        Bits optional = 0;
        for (int e : a)
            if (e >= 0)
                optional |= bit(e);
        check(optional);
        Bits dis = connector ? edge(image[joint[0]], image[joint[1]]) : 0;
        if (dis) {
            if (a[0] < 0 ? (holes & dis)
                         : (a[1] < 0 ? star[a[0]] & dis : pairhole[a[0]][a[1]] & dis))
                return;
        } else {
            if (a[0] < 0) {
                early = true;
                return;
            }
            if (a[1] < 0   ? ban & bit(a[0])
                : a[2] < 0 ? deny[a[0]] & bit(a[1])
                           : extra[a[0]][a[1]] & bit(a[2]))
                return;
        }

        int other[N];
        iota(other, other + N, 0);
        auto assign = [&](auto &&self, int j, int av) -> void {
            if (j < outs) {
                for (int v = av; v; v &= v - 1) {
                    int x = __builtin_ctz(v);
                    other[c + j] = x;
                    self(self, j + 1, av ^ (1 << x));
                }
                return;
            }
            for (int s = 0; s < c; s++)
                for (int sign : {1, -1}) {
                    for (int y = 0; y < c; y++)
                        other[y] = (s + sign * y + c) % c;
                    auto move = [&](int u) { return u < 0 ? -1 : id[other[lo[u]]][other[hi[u]]]; };
                    Bits dd = dis ? bit(move(fst(dis))) : 0;
                    update(move(a[0]), move(a[1]), move(a[2]), dd);
                }
        };
        assign(assign, 0, (1 << N) - (1 << c));
    }
    void run(int i, int busy, int outs) {
        if (early)
            return;
        if (i == int(paths.size())) {
            collect(outs);
            return;
        }
        auto &p = paths[i];
        int length = int(p.size());
        if (length == 1 && outs < N - c && i > 0) {
            image[p.front()] = c + outs;
            run(i + 1, busy, outs + 1);
        }
        for (int s = 0; s < (i == 0 ? 1 : c); s++)
            for (int dir = 0; dir <= (i != 0 && length > 1); dir++) {
                int mask = 0;
                for (int j = 0; j < length; j++) {
                    int x = (s + (dir ? -j : j) + c) % c;
                    image[p[j]] = x;
                    mask |= 1 << x;
                }
                if (!(mask & busy))
                    run(i + 1, busy | mask, outs);
            }
    }

    void layered(int i, int busy, bool usedP, bool onC) {
        if (early)
            return;
        if (i == int(paths.size())) {
            if (usedP)
                collect(0);
            return;
        }
        auto &p = paths[i];
        int n = int(p.size());
        if (n == 1) {
            if (!usedP)
                return;
            for (int u = 0; u < N; u++)
                if (!(busy >> u & 1)) {
                    image[p.front()] = u;
                    layered(i + 1, busy | (1 << u), true, true);
                }
            return;
        }
        for (int s = 0; s + n <= lengthP; s++)
            for (int dir = 0; dir <= 1; dir++) {
                int mask = ((1 << n) - 1) << (s + c);
                if (mask & busy)
                    continue;
                for (int j = 0; j < n; j++)
                    image[p[j]] = c + s + (dir ? n - 1 - j : j);
                layered(i + 1, busy | mask, true, onC);
            }
        if (n <= c)
            for (int s = 0; s < (onC ? c : 1); s++)
                for (int dir = 0; dir <= onC; dir++) {
                    int mask = 0;
                    for (int j = 0; j < n; j++) {
                        int x = (s + (dir ? -j : j) + c) % c;
                        image[p[j]] = x;
                        mask |= 1 << x;
                    }
                    if (!(mask & busy))
                        layered(i + 1, busy | mask, usedP, true);
                }
    }
    void build(int vertices, Edges edges, int budget, int h = -1) {
        verticesToCheck = vertices;
        maps = edges;
        connector = h >= 0;
        if (h >= 0) {
            assert(__builtin_popcount(adj[h]) == 2);
            joint[0] = __builtin_ctz(adj[h]);
            joint[1] = __builtin_ctz(adj[h] & (adj[h] - 1));
        }
        for (int breaks = 0; breaks < (1 << edges.size()); breaks++) {
            if (__builtin_popcount(breaks) > budget)
                continue;
            int f[N] = {};
            gaps.clear();
            paths.clear();
            bool ok = true;
            for (int u = 0; u < int(edges.size()); u++) {
                auto [x, y] = edges[u];
                if (breaks >> u & 1)
                    gaps.emplace_back(x, y);
                else {
                    f[x] |= 1 << y;
                    f[y] |= 1 << x;
                }
            }
            int seen = 0, needed = 0;
            for (int u = 0; u < N; u++)
                if (vertices >> u & 1) {
                    if (__builtin_popcount(f[u]) > 2) {
                        ok = false;
                        break;
                    }
                    if (f[u])
                        needed++;
                }
            if (!ok || needed > c + lengthP)
                continue;
            for (int u = 0; u < N; u++)
                if ((vertices >> u & 1) && !(seen >> u & 1) && __builtin_popcount(f[u]) <= 1) {
                    paths.emplace_back();
                    int w = u;
                    for (;;) {
                        paths.back().push_back(w);
                        seen |= 1 << w;
                        int v = f[w] & ~seen;
                        if (!v)
                            break;
                        w = __builtin_ctz(v);
                    }
                }
            if (seen != vertices)
                continue;
            sort(paths.begin(), paths.end(),
                 [](const auto &a, const auto &b) { return a.size() > b.size(); });
            if (paths.empty() || paths.front().size() < 2)
                continue;
            if (lengthP)
                layered(0, 0, false, false);
            else
                run(0, 0, 0);
        }
    }
};
// Masks use only optional edges. A failure to generate a witness weakens pruning.
void prepare() {
    early = false;
    Layout w;
    w.build(core, F, 3);
    if (early)
        return;
    for (int len = c + 1; len <= min(c + 2, N); len++) {
        Edges cyc;
        for (int a = 0; a < len; a++)
            cyc.emplace_back(a, (a + 1) % len);
        w.build((1 << len) - 1, cyc, 3);
    }
    for (int v = 0; v < N; v++)
        if (__builtin_popcount(adj[v]) == 2) {
            Edges cut;
            for (auto [x, y] : F)
                if (v != x && v != y)
                    cut.emplace_back(x, y);
            int vertices = (core ^ (1 << v)) | adj[v];
            w.build(vertices, cut, 2, v);
        }
}

struct Node {
    Bits active, set, conf[M], rel;
    void add(int e) {
        assert(active & bit(e));
        set |= bit(e);
        active &= ~(bit(e) | conf[e]);
        rel |= star[e];
        each(k, set) rel |= pairhole[e][fst(k)];
        each(k, active) {
            int u = fst(k);
            conf[u] |= extra[e][u];
        }
    }
    // Partition a set into cliques of pairwise incompatible edges.
    int cost(Bits a) const {
        int value = 0;
        while (a) {
            value++;
            Bits b = a;
            while (b) {
                int j = fst(b);
                a ^= bit(j);
                b &= conf[j];
            }
        }
        return value;
    }
    bool possible() {
        if (!rel)
            return true;
        int adjm[N] = {}, d[N] = {};
        int ac = 0;
        each(r, rel) {
            int i = fst(r), x = lo[i], y = hi[i];
            adjm[x] |= 1 << y;
            adjm[y] |= 1 << x;
            ac |= (1 << x) | (1 << y);
        }
        for (int k = ac; k; k &= k - 1) {
            int x = __builtin_ctz(k);
            d[x] = N - pop(inc[x] & (set | fixedcycle)) - cost(inc[x] & active);
            if (x >= c) {
                int top = c / 2 + pop(inc[x] & outer & (set | active | fixedcycle));
                d[x] = max(d[x], N - top);
            }
        }
        // Lower estimates for the number of low neighbors. A clique
        // of pairs known to have no shared low needs disjoint sets.
        for (int k = ac; k; k &= k - 1) {
            int x = __builtin_ctz(k);
            for (int r = adjm[x]; r; r &= r - 1) {
                int y = __builtin_ctz(r);
                if (y < x)
                    continue;
                if (d[x] + d[y] > N)
                    return false;
                int pool = adjm[x] & adjm[y];
                int t = d[x] + d[y];
                while (pool) {
                    int pick = __builtin_ctz(pool);
                    for (int v = pool; v; v &= v - 1) {
                        int b = __builtin_ctz(v);
                        if (d[b] > d[pick])
                            pick = b;
                    }
                    t += d[pick];
                    if (t > N)
                        return false;
                    pool &= adjm[pick];
                }
            }
        }
        return true;
    }
};
// Branch on the last selected edge in a clique-ordered list. Earlier
// cliques bound the number of edges still available when the suffix is absent.
bool solve(Node &node, int need) {
    if (found || early || used > limit)
        return false;
    ++used;
    if (pop(node.active) < need)
        return true;
    if (!node.possible())
        return true;
    if (need <= 0) {
        found = true;
        return false;
    }
    Bits rest = node.active;
    int count = 0;
    int vals[M], sizes[M], i = 0;
    while (rest) {
        auto pool = rest;
        count++;
        while (pool) {
            int x = fst(pool);
            vals[i] = x;
            sizes[i++] = count;
            rest ^= bit(x);
            pool &= node.conf[x];
        }
        if (count + pop(rest) < need)
            return true;
    }
    while (i > 0) {
        --i;
        if (sizes[i] < need)
            return true;
        int e = vals[i];
        Node below = node;
        below.add(e);
        if (!solve(below, need - 1))
            return false;
        node.active ^= bit(e);
    }
    return true;
}

bool outside_color() {
    // No exterior edges. Every outside vertex sees at least N-floor(c/2) lows.
    // Pick a cycle vertex of small high degree by averaging over C.
    int col[N] = {}, seen = 1;
    for (int j = 0; j < N; j++)
        for (auto [x, y] : tree)
            for (auto [v, w] : Edges{{x, y}, {y, x}}) {
                if ((seen >> v & 1) && !(seen >> w & 1)) {
                    col[w] = 1 - col[v];
                    seen |= 1 << w;
                }
            }
    assert(seen == (1 << N) - 1);
    int b = c / 2, z = c - 1 + (N - c) * b / c;
    for (int i = 0; i < 2; i++) {
        int cnt = count(col, col + N, i);
        if (cnt > N - c + 1)
            continue;
        for (int h = 0; h < N; h++)
            if (col[h] == i) {
                vector<int> d;
                for (int u = 0; u < N; u++)
                    if (col[u] != i) {
                        int loss = b * __builtin_popcount(adj[u]);
                        if (cnt > N - c && (adj[u] >> h & 1))
                            loss += z - b;
                        d.push_back(N - loss);
                    }
                sort(d.begin(), d.end());
                bool ok = true;
                for (int j = 0; j < int(d.size()); j++)
                    ok &= (d[j] > j);
                if (ok)
                    return true;
            }
    }
    return false;
}
// r = 0 tries without any exterior path assumption. Otherwise fix a
// longest exterior path with r vertices, in order starting at c.
bool search1(int r) {
    if (r == 1 && outside_color())
        return true;
    lengthP = 0;
    prepare();
    if (early)
        return true;
    if (r >= 2) {
        for (int v = c; v < c + r - 1; v++)
            fixedcycle |= edge(v, v + 1);
        lengthP = r;
        prepare();
        if (early)
            return true;
        for (int u = c; u < c + r; u++)
            for (int v = u; v < c + r; v++)
                for (int i = 0; i < c; i++)
                    for (int j = 0; j < c; j++)
                        if (i != j) {
                            int d = abs(i - j);
                            if (min(d, c - d) < 2 + v - u) {
                                deny[id[i][u]] |= edge(j, v);
                                deny[id[j][v]] |= edge(i, u);
                            }
                        }
        for (int v = c + r; v < N; v++) {
            ban |= edge(c, v) | edge(c + r - 1, v);
            for (int x = c + 1; x < c + r - 1; x++)
                for (int e : {id[c][x + 1], id[c + r - 1][x - 1]}) {
                    deny[e] |= edge(x, v);
                    deny[id[x][v]] |= bit(e);
                }
        }
        if (r == 2) {
            // All exterior paths have order at most two.
            for (int i = c; i < N; i++)
                for (int j = c; j < N; j++)
                    if (i != j)
                        for (int y = c; y < N; y++)
                            if (y != i && y != j)
                                deny[id[i][j]] |= edge(i, y);
        }
    } else if (r == 1)
        ban |= outer;
    int base = pop(fixedcycle);
    Node top;
    top.set = 0;
    top.active = ALL & ~(fixedcycle | ban);
    top.rel = holes;
    copy(deny, deny + M, top.conf);
    if (top.cost(top.active) + base < lower)
        return true;
    // Fix the shortest chord span, if present. Rotate a witness chord to 0,z.
    for (int z = 2; z <= c / 2; z++) {
        int e = id[0][z];
        if (top.active & bit(e)) {
            Node a = top;
            a.add(e);
            if (!solve(a, lower - base - 1))
                return false;
        }
        top.active &= ~chords[z];
    }
    return solve(top, lower - base);
}
int branch;
bool search() {
    branch = 0;
    if (c >= N - 1)
        return search1(0);
    auto maxnodes = limit;
    limit = min(limit, 20000LL);
    bool trial = search1(0);
    limit = maxnodes;
    if (trial)
        return true;
    found = false;
    Bits base = fixedcycle;
    // This second pass covers every possible exterior path order.
    for (int r = N - c; r >= 1; r--) {
        branch = r;
        fixedcycle = base;
        fill(deny, deny + M, 0);
        fill(star, star + M, 0);
        for (int i = 0; i < M; i++) {
            fill(extra[i], extra[i] + M, 0);
            fill(pairhole[i], pairhole[i] + M, 0);
        }
        ban = holes = 0;
        if (!search1(r))
            return false;
    }
    return true;
}
int main() {
    init();
    int rows = -1;
    cin >> rows;
    assert(cin && rows > 0);
    for (int t = 0; t < rows; t++) {
        cin >> ncase;
        readcase();
        limit = 100000000;
        bool ok = search();
        // A node limit, an incomplete record or an inconclusive case
        // is a failed replay. The checker never accepts an incomplete search.
        cout << ncase << " " << c << " " << lower << " " << upper << " "
             << (ok      ? "closed"
                 : found ? "open"
                         : "limit")
             << " " << used << " " << branch << "\n";
        if (!ok)
            return 1;
    }
    string extraInput;
    if (cin >> extraInput)
        return 2;
    return cin.eof() ? 0 : 3;
}
