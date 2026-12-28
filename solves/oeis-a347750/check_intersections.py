"""Enumerate intersections from all vertex pairs using homogeneous integers."""

from itertools import combinations, product
from math import gcd


def cross(u, v):
    a, b, c = u
    d, e, f = v
    return b * f - c * e, c * d - a * f, a * e - b * d


def normalize(u):
    a, b, c = u
    scale = gcd(a, b, c)
    if (c or b or a) < 0:
        scale = -scale
    return a // scale, b // scale, c // scale


def counts(n):
    vertices = [(x, y, 1) for x, y in product(range(n + 1), range(2))]
    lines = {normalize(cross(a, b)) for a, b in combinations(vertices, 2)}
    points = set()
    for a, b in combinations(lines, 2):
        p = cross(a, b)
        if p[2]:
            points.add(normalize(p))
    inside = sum(0 < t < z for _, t, z in points)
    middle = sum(2 * t == z for _, t, z in points)
    assert middle == max(0, 2 * n - 1)
    return len(points), inside


if __name__ == "__main__":
    for n in range(43):
        total, interior = counts(n)
        assert total == (2 * interior + 3 if n else 0)
        print(n, total, interior)
