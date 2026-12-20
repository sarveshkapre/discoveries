// Bound the edges of a square-free prediction by fixing its occupied point types.
#define main prior_wiring_census_main
#include "../../verify_three.cpp"
#undef main
#include <iostream>
#include <string>

using Mask = std::uint32_t;
using std::popcount;
using std::vector;

struct Search {
    int degree;                    // Zero checks the affine bound for all degrees >= 4.
    int maximum = -1000, maxSlope = 0, atFour = -1000;
    std::uint64_t supports = 0, families = 0;
    Mask privateRows = 0, fixedPoint = 0; // All distinguished point types have one physical copy.
    vector<Mask> choices, selected, compatible;

    void visit(Mask remaining, Mask seen, Mask repeated, int ordinaryEdges, bool testFour) {
        ++families;
        int slope = popcount(privateRows);
        int intercept = ordinaryEdges;
        Mask freeLeaf = seen & ~repeated & ~privateRows & ~fixedPoint;
        for (Mask column : selected) {
            if (column & freeLeaf) {
                ++slope;
                intercept -= popcount(column);
            }
        }
        maxSlope = std::max(maxSlope, slope);
        int evaluationDegree = degree ? degree : (fixedPoint ? 6 : 4);
        int value = evaluationDegree * slope + intercept;
        maximum = std::max(maximum, value);
        if (testFour) atFour = std::max(atFour, 4 * slope + intercept);
        while (remaining) {
            int index = std::countr_zero(remaining);
            remaining &= remaining - 1;
            Mask column = choices[index];
            selected.push_back(column);
            visit(remaining & compatible[index], seen | column, repeated | (seen & column),
                  ordinaryEdges + popcount(column & ~privateRows),
                  testFour && (!degree || popcount(column) <= 4));
            selected.pop_back();
        }
    }

    void run(const Matrix& host, const vector<int>& pointTypes, const vector<int>& lineTypes,
             const vector<std::pair<int,int>>& errors) {
        const int n = int(host.size());
        const Mask ordinaryMask = (Mask{1} << n) - 1;
        fixedPoint = ((Mask{1} << pointTypes.size()) - 1) << n;
        vector<Mask> columns(host.begin(), host.end()), distinguished;
        for (unsigned k = 0; k < pointTypes.size(); ++k)
            for (int j = 0; j < n; ++j)
                if (host.at(pointTypes[k]) & bit(j)) columns[j] |= Mask{1} << (n+k);
        for (int j : lineTypes) distinguished.push_back(columns.at(j));
        for (auto [point,line] : errors) {
            Mask entry = Mask{1} << (n+point);
            if (!(distinguished.at(line) & entry))
                throw std::invalid_argument("each exceptional cell must be a distinct prediction");
            distinguished[line] &= ~entry;
        }
        for (Mask ordinary = 0; ordinary <= ordinaryMask; ++ordinary) {
            Mask rows = ordinary | fixedPoint, seen = 0, repeated = 0;
            bool possible = true, testFour = true;
            selected.clear();
            for (Mask column : distinguished) {
                Mask neighbors = column & rows;
                if (!neighbors) continue;
                if (degree && popcount(neighbors) > degree) possible = false;
                for (Mask prior : selected)
                    if (popcount(neighbors & prior) > 1) possible = false;
                selected.push_back(neighbors);
                repeated |= seen & neighbors;
                seen |= neighbors;
                if (degree && popcount(neighbors) > 4) testFour = false;
            }
            if (!possible) continue;
            ++supports;
            privateRows = 0;
            choices.clear();
            for (Mask raw : columns) {
                Mask y = raw & rows;
                int width = popcount(y);
                if (width == 1) privateRows |= y;
                if (width < 2 || (degree && width > degree)) continue;
                if (std::any_of(selected.begin(), selected.end(),
                                [y](Mask line){ return popcount(y & line) > 1; })) continue;
                if (std::find(choices.begin(), choices.end(), y) == choices.end())
                    choices.push_back(y);
            }
            compatible.assign(choices.size(), 0);
            for (unsigned i = 0; i < choices.size(); ++i)
                for (unsigned j = 0; j < i; ++j)
                    if (popcount(choices[i] & choices[j]) <= 1)
                        compatible[j] |= Mask{1} << i;
            int ordinaryEdges = 0;
            for (Mask column : selected) ordinaryEdges += popcount(column & ~privateRows);
            visit((Mask{1} << choices.size()) - 1, seen, repeated, ordinaryEdges, testFour);
        }
    }
};

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--hosts") {
        for (int w = 64; w < 512; ++w) {
            std::cout << w;
            for (Word row : build({0, 0, w&1, (w>>1)&1, (w>>2)&3, (w>>4)&3}, w>>6))
                std::cout << ' ' << row;
            std::cout << '\n';
        }
        return 0;
    }
    if (argc != 3 && argc != 5 && argc != 9) return 2;
    int w = std::stoi(argv[1]), degree = std::stoi(argv[2]);
    if (w < 64 || w >= 512 || degree < 0 || degree > 31) return 2;
    Matrix host = build({0, 0, w&1, (w>>1)&1, (w>>2)&3, (w>>4)&3}, w>>6);
    int r = -1, c = -1;
    vector<int> points, lines;
    vector<std::pair<int,int>> errors;
    if (argc >= 5) {
        r = std::stoi(argv[3]); c = std::stoi(argv[4]);
        points.push_back(r); lines.push_back(c); errors.emplace_back(0,0);
    }
    if (argc == 9) {
        int r2 = std::stoi(argv[5]), c2 = std::stoi(argv[6]);
        int sameRow = std::stoi(argv[7]), sameColumn = std::stoi(argv[8]);
        if ((sameRow != 0 && sameRow != 1) || (sameColumn != 0 && sameColumn != 1) ||
            (sameRow && sameColumn) || (sameRow && r != r2) || (sameColumn && c != c2)) return 2;
        if (!sameRow) points.push_back(r2);
        if (!sameColumn) lines.push_back(c2);
        errors.emplace_back(int(points.size())-1, int(lines.size())-1);
    }
    Search search{degree};
    search.run(host, points, lines, errors);
    std::cout << w << ' ' << degree << ' ' << r << ' ' << c << ' ' << search.maximum << ' '
              << search.maxSlope << ' ' << search.atFour << ' ' << search.supports << ' ' << search.families << '\n';
}
