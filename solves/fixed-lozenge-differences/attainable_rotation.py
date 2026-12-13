"""Count invariant 15-lozenge tilings by adding the conflicts between orbits."""

from itertools import combinations
from math import comb

from rotation import orbits


def conflicts(side):
    cells = list(orbits(side))
    edges = []
    for (i, (down_i, up_i)), (j, (down_j, up_j)) in combinations(enumerate(cells), 2):
        if not down_i.isdisjoint(down_j) or not up_i.isdisjoint(up_j):
            edges.append((i, j))
    return len(cells), edges


def independent_triples(vertices, neighbors):
    """Exclude triples containing an edge, undoing wedge and triangle overlap."""
    inside = {v: neighbors[v] & vertices for v in vertices}
    edges = sum(map(len, inside.values())) // 2
    wedges = sum(comb(len(row), 2) for row in inside.values())
    triangles = sum(
        sum(x > w for x in row & inside[w])
        for v, row in inside.items()
        for w in row
        if v < w
    )
    return comb(len(vertices), 3) - (len(vertices) - 2) * edges + wedges - triangles


def invariant_count(side):
    size, edges = conflicts(side)
    vertices = set(range(size))
    neighbors = [set() for _ in vertices]
    count = comb(size, 5)
    for a, b in edges:
        allowed = vertices - {a, b} - neighbors[a] - neighbors[b]
        count -= independent_triples(allowed, neighbors)
        neighbors[a].add(b)
        neighbors[b].add(a)
    return count


def direct_count(side):
    size, edges = conflicts(side)
    bad = set(edges)
    return sum(
        not any(pair in bad for pair in combinations(selected, 2))
        for selected in combinations(range(size), 5)
    )


def main():
    for side in (7, 8, 10):
        assert invariant_count(side) == direct_count(side)

    for order, side in ((30, 37), (31, 38)):
        terms = [
            (side - s, ((-1) ** s * comb(order, s)) % 3)
            for s in range(order + 1)
            if comb(order, s) % 3
        ]
        values = [(n, weight, invariant_count(n)) for n, weight in terms]
        residue = sum(weight * value for _, weight, value in values) % 3
        print(order, side, values, residue)


if __name__ == "__main__":
    main()
