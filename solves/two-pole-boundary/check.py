"""Count all proper 2-homogeneous extensions of the named boundary colors."""
from itertools import product


def extension_count(internal, edge_list, boundary, palette):
    """The color names on p,q,x,y are fixed. Only other internal vertices vary."""
    vertices = internal + "xy"
    edges = [(vertices.index(a), vertices.index(b)) for a, b in edge_list.split()]
    neighbors = [set() for _ in vertices]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    assert all(len(n) == 3 for n in neighbors[:-2])
    assert all(len(n) == 1 for n in neighbors[-2:])
    fixed = dict(zip("pqxy", map(int, boundary)))
    free = [vertices.index(v) for v in internal if v not in fixed]
    colors = [fixed.get(v, -1) for v in vertices]
    count = 0
    for assignment in product(range(palette), repeat=len(free)):
        for i, color in zip(free, assignment):
            colors[i] = color
        if any(colors[i] == colors[j] for i, j in edges):
            continue
        if all(len({colors[i] for i in n}) == 2 for n in neighbors[:-2]):
            count += 1
    return count


def main():
    h = ("pquvabstrw", "pu pv qu qv ua vb ab as bt sr sw tr tw rw px qy")
    u = ("pqabcd", "pc pd aq ac ad bq bc bd px qy")
    patterns = set()
    for p, q, x, y in product(range(4), repeat=4):
        if p != x and q != y:
            boundary = (p, q, x, y)
            labels = list(dict.fromkeys(boundary))
            patterns.add("".join(str(labels.index(c)) for c in boundary))
    assert len(patterns) == 7
    print("boundary  H(four colors)  U(four colors)")
    for boundary in sorted(patterns):
        h_count = extension_count(*h, boundary, 4)
        u_count = extension_count(*u, boundary, 4)
        print(f"{boundary:>8}  {h_count:>14}  {u_count:>14}")
        assert (h_count > 0) == (len(set(boundary)) <= 3)
        assert u_count > 0
    five = extension_count(*h, "0123", 5)
    assert five > 0
    print("H completions of 0123 with a fixed five-color palette:", five)


if __name__ == "__main__":
    main()
