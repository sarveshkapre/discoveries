"""Count rotation-invariant nine-lozenge tilings directly.

An orbit has one edge of each orientation. Its representative points from
down triangle (x,y,z) to up triangle (x+1,y,z).
"""
from itertools import combinations
from math import comb


def orbits(n):
    for x in range(n - 1):
        for y in range(n - 1 - x):
            z = n - 2 - x - y
            down = {(x, y, z), (z, x, y), (y, z, x)}
            up = {(x + 1, y, z), (z, x + 1, y), (y, z, x + 1)}
            if len(down) == len(up) == 3:
                yield down, up


def invariant(n):
    cells = list(orbits(n))
    neighbors = [set() for cell in cells]
    for (i, (d1, u1)), (j, (d2, u2)) in combinations(enumerate(cells), 2):
        if not d1.isdisjoint(d2) or not u1.isdisjoint(u2):
            neighbors[i].add(j)
            neighbors[j].add(i)
    edge_count = sum(map(len, neighbors)) // 2
    wedges = sum(comb(len(neighborhood), 2) for neighborhood in neighbors)
    triangles = sum(len(neighbors[i] & neighbors[j]) for i, ns in enumerate(neighbors) for j in ns) // 6
    return comb(len(cells), 3) - (len(cells) - 2) * edge_count + wedges - triangles


def main():
    for order, n in ((18, 22), (19, 23)):
        terms = [(n - s, ((-1) ** s * comb(order, s)) % 3)
                 for s in range(order + 1) if comb(order, s) % 3]
        values = [(i, mult, invariant(i)) for i, mult in terms]
        print(order, n, values, sum(mult * v for i, mult, v in values) % 3)


if __name__ == "__main__":
    main()
