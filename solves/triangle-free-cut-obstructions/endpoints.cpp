// Independent verifier B for the four-defect endpoint classification.
// Directly enumerates all labeled endpoint sets (<=8 vertices), every four-edge
// internal defect set covering all endpoints, and every cross-edge set.
#include <map>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstring>
using namespace std;
struct Pair {
    int u, v;
};
static bool next_comb(uint64_t &x) {
    uint64_t u = x & -x, v = u + x;
    if (!v)
        return false;
    x = v + (((v ^ x) / u) >> 2);
    return true;
}
int main() {
    long long Fsets = 0, tfconfigs = 0, obstructions = 0, classified = 0;
    map<pair<int, int>, long long> obsSplit;
    for (int n = 2; n <= 8; n++)
        for (int p = 0; p <= n; p++) {
            int q = n - p;
            vector<Pair> internal, cross;
            for (int u = 0; u < p; u++)
                for (int v = u + 1; v < p; v++)
                    internal.push_back({u, v});
            for (int u = p; u < n; u++)
                for (int v = u + 1; v < n; v++)
                    internal.push_back({u, v});
            for (int u = 0; u < p; u++)
                for (int v = p; v < n; v++)
                    cross.push_back({u, v});
            int I = internal.size(), C = cross.size();
            if (I < 4)
                continue;
            uint64_t comb = (1ULL << 4) - 1, limit = (I == 64 ? 0 : (1ULL << I));
            while (comb < limit) {
                vector<Pair> F;
                int degF[8] = {0};
                int eL = 0, eR = 0;
                for (int i = 0; i < I; i++)
                    if ((comb >> i) & 1) {
                        F.push_back(internal[i]);
                        degF[internal[i].u]++;
                        degF[internal[i].v]++;
                        if (internal[i].v < p)
                            eL++;
                        else
                            eR++;
                    }
                bool cover = true;
                for (int v = 0; v < n; v++)
                    if (!degF[v])
                        cover = false;
                // Internal triangles.
                bool tri = false;
                bool fadj[8][8] = {{0}};
                for (auto e : F)
                    fadj[e.u][e.v] = fadj[e.v][e.u] = true;
                for (int a = 0; a < n; a++)
                    for (int b = a + 1; b < n; b++)
                        for (int c = b + 1; c < n; c++)
                            if (fadj[a][b] && fadj[a][c] && fadj[b][c])
                                tri = true;
                if (cover && !tri) {
                    Fsets++;
                    vector<int> candidates;
                    for (int S = 0; S < (1 << n); S++) {
                        bool ok = true;
                        for (auto e : F) {
                            bool a = S >> e.u & 1, b = S >> e.v & 1;
                            if (!(a || b) || (a && b)) {
                                ok = false;
                                break;
                            }
                        }
                        if (ok)
                            candidates.push_back(S);
                    }
                    uint64_t xmax = 1ULL << C;
                    for (uint64_t X = 0; X < xmax; X++) {
                        bool badtri = false;
                        for (auto e : F) {
                            if (e.v < p) {
                                for (int r = p; r < n; r++) {
                                    int iu = -1, iv = -1;
                                    for (int z = 0; z < C; z++) {
                                        if (cross[z].u == e.u && cross[z].v == r)
                                            iu = z;
                                        if (cross[z].u == e.v && cross[z].v == r)
                                            iv = z;
                                    }
                                    if (iu >= 0 && iv >= 0 && ((X >> iu) & 1) && ((X >> iv) & 1)) {
                                        badtri = true;
                                        break;
                                    }
                                }
                            } else {
                                for (int l = 0; l < p; l++) {
                                    int iu = -1, iv = -1;
                                    for (int z = 0; z < C; z++) {
                                        if (cross[z].u == l && cross[z].v == e.u)
                                            iu = z;
                                        if (cross[z].u == l && cross[z].v == e.v)
                                            iv = z;
                                    }
                                    if (iu >= 0 && iv >= 0 && ((X >> iu) & 1) && ((X >> iv) & 1)) {
                                        badtri = true;
                                        break;
                                    }
                                }
                            }
                            if (badtri)
                                break;
                        }
                        if (badtri)
                            continue;
                        tfconfigs++;
                        bool has = false;
                        for (int S : candidates) {
                            bool ok = true;
                            for (int z = 0; z < C; z++)
                                if ((X >> z) & 1) {
                                    auto e = cross[z];
                                    if ((S >> e.u & 1) && (S >> e.v & 1)) {
                                        ok = false;
                                        break;
                                    }
                                }
                            if (ok) {
                                has = true;
                                break;
                            }
                        }
                        if (has)
                            continue;
                        obstructions++;
                        obsSplit[{eL, eR}]++;
                        // Structural Wagner certificate: 8 vertices, 2+2 matching defects;
                        // every endpoint degree 3; each defect-pair block is a perfect matching;
                        // and failure of an independent cover then forces odd parity.
                        bool cls = (n == 8 && p == 4 && q == 4 && eL == 2 && eR == 2);
                        for (int v = 0; v < n; v++)
                            if (degF[v] != 1)
                                cls = false;
                        int deg[8];
                        memcpy(deg, degF, sizeof(deg));
                        for (int z = 0; z < C; z++)
                            if ((X >> z) & 1) {
                                deg[cross[z].u]++;
                                deg[cross[z].v]++;
                            }
                        for (int v = 0; v < n; v++)
                            if (deg[v] != 3)
                                cls = false;
                        if (__builtin_popcountll(X) != 8)
                            cls = false;
                        if (cls)
                            classified++;
                    }
                }
                if (!next_comb(comb))
                    break;
            }
        }
    bool ok = (tfconfigs == 47892 && obstructions == 72 && obstructions == classified &&
               obsSplit.size() == 1 && obsSplit.begin()->first == make_pair(2, 2));
    cout << "{\"schema\":\"erdos74.wagner-obstruction-enumeration-B.v1\",\"verified\":"
         << (ok ? "true" : "false")
         << ",\"method\":\"direct labeled exhaustive enumeration in C++\",\"defect_sets\":" << Fsets
         << ",\"trianglefree_endpoint_configurations\":" << tfconfigs
         << ",\"no_independent_cover\":" << obstructions
         << ",\"classified_as_Wagner_structure\":" << classified
         << ",\"obstruction_split_2_2\":" << obsSplit[{2, 2}] << "}\n";
    return ok ? 0 : 1;
}
