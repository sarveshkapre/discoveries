"""Count rotation-fixed matchings using vertex deletion in a weighted quotient graph."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb


def rotations(point):
    x, y, z = point
    return (point, (y, z, x), (z, x, y))


def board(side, quotient):
    """Each edge orbit retaining all its endpoints represents one selectable triple."""
    seen = set()
    neighbors = defaultdict(Counter)
    for x in range(side - 1):
        for y in range(side - 1 - x):
            down = (x, y, side - 2 - x - y)
            for axis in range(3):
                up = tuple(v + (i == axis) for i, v in enumerate(down))
                if quotient:
                    ds, us = rotations(down), rotations(up)
                    edge = min(zip(ds, us))
                    if edge in seen or len(set(ds)) < 3 or len(set(us)) < 3:
                        continue
                    seen.add(edge)
                    a, b = (0, min(ds)), (1, min(us))
                else:
                    a, b = (0, down), (1, up)
                neighbors[a][b] += 1
                neighbors[b][a] += 1
    return neighbors


def matching_counts(graph, degree):
    """Compute [z^j] M_G(z) through the requested degree."""
    def ratio(vertex, removed, j):
        # M_(G-v)/M_G = 1 / (1 + z Sum_u multiplicity(v,u) M_(G-v-u)/M_(G-v)).
        total = [0] * j
        if j:
            smaller = removed | {vertex}
            for u, weight in graph[vertex].items():
                if u not in smaller:
                    for i, value in enumerate(ratio(u, smaller, j - 1)):
                        total[i] += weight * value
        series = [1]
        for t in range(1, j + 1):
            series.append(-sum(total[i] * series[t - 1 - i] for i in range(t)))
        return series

    sums = [0] * (degree + 1)
    for v in graph:
        for j, value in enumerate(ratio(v, set(), degree)):
            sums[j] += value
    coefficients = [1]
    for j in range(1, degree + 1):
        # Each j-matching avoids |V|-2j vertices. Sum_v M_(G-v) = |V| M_G - 2z M'_G.
        numerator = -sum(coefficients[j-i] * sums[i] for i in range(1, j + 1))
        value, remainder = divmod(numerator, 2 * j)
        assert remainder == 0 and value >= 0
        coefficients.append(value)
    return coefficients


def verify_small():
    for side in range(2, 6):
        for quotient in (True, False):
            graph = board(side, quotient)
            edges = [(u, v) for u in graph if u[0] == 0
                     for v, weight in graph[u].items() for _ in range(weight)]
            for j, count in enumerate(matching_counts(graph, 3)):
                direct = sum(len({v for e in subset for v in e}) == 2 * j
                             for subset in combinations(edges, j))
                assert direct == count


if __name__ == "__main__":
    verify_small()
    for k, order, end, expected in [(9, 18, 22, 2), (9, 19, 23, 1),
                                     (15, 30, 37, 1), (15, 31, 38, 2)]:
        terms = []
        for offset in range(order + 1):
            weight = (-1)**offset * comb(order, offset) % 3
            if weight:
                side = end - offset
                value = matching_counts(board(side, True), k // 3)[-1]
                terms.append((side, weight, value))
        residue = sum(w * v for _, w, v in terms) % 3
        print(f"k={k} order={order} side={end} terms={terms} residue={residue}", flush=True)
        assert residue == expected
