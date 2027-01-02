"""A finite cross-check of the comparison on pp. 38–39, including nonunits.

Build the two-color graph by intersecting coordinate lines with the two
layers. Compare *every* adjacency in each actual connected component with
the graph obtained by starting from a cycle and gluing copies by a perfect
matching. No entropy inequalities or claimed component counts enter the
construction. See grid.py for the separate conditional entropy windows.
"""
from collections import defaultdict
from itertools import product
from math import gcd
from finite import require


def projection(h, d, i, j):
    graph = defaultdict(set)
    # Choose all coordinates other than the moving axis. Recover the missing
    # one separately for each color. This works even when h is composite.
    for fixed in product(range(h), repeat=d-1):
        for k in range(d):
            def point(c):
                x = fixed[:k] + ((c - sum(fixed)) % h,) + fixed[k:]
                return (c, x[1:])
            a, b = point(i), point(j)
            graph[a].add(b)
            graph[b].add(a)
    return graph


def recursive_graph(q, d):
    # Match both ends of a 2q-cycle. Last coordinates number the copies.
    edges = {((x,), (y % q,)) for x in range(q) for y in [x, x+1]}
    for k in range(1, d-1):
        edges = {(a+(z,), b+(z,)) for a,b in edges for z in range(q)}
        edges.update((a+(z,), a+((z+1) % q,))
                     for a in product(range(q), repeat=k) for z in range(q))
    return edges


def components(graph):
    left = set(graph)
    while left:
        root = left.pop()
        found, todo = {root}, [root]
        while todo:
            x = todo.pop()
            for y in graph[x]:
                if y in left:
                    found.add(y)
                    left.remove(y)
                    todo.append(y)
        yield found


def compare(h, d, i, j, *, wrong_order=False, omit=False):
    graph = projection(h,d,i,j)
    if omit:
        a = next(iter(graph))
        b = graph[a].pop()
        graph[b].remove(a)
    g = gcd(h, j-i)
    q = h if wrong_order else h//g
    expected = recursive_graph(q,d)
    count = 0
    for block in components(graph):
        require(len(block) == 2*q**(d-1), "wrong component size")
        base = next(iter(block))[1]
        coordinates = [{(b+t*(j-i)) % h:t for t in range(q)} for b in base]
        def image(p):
            return tuple(coords[x] for coords,x in zip(coordinates,p))
        actual = {(image(x),image(y)) for c,x in block if c==i
                  for side,y in graph[c,x] if side==j}
        require(actual == expected, "cyclic matching differs")
        count += 1
    require(count == g**(d-1), "wrong number of components")
    return q,count,count*len(expected)


if __name__ == "__main__":
    orders = set()
    cases = components_seen = edges = 0
    for h in range(3,14):
        # Each difference fits in r colors for some 2r-1 <= h.
        for step in range(1,(h-1)//2+1):
            for d in (2,3,4):
                for i,j in [(0,step),(step,0)]:
                    q,c,e = compare(h,d,i,j)
                    cases += 1
                    components_seen += c
                    edges += e
                    orders.add(q)
    require({3,4,5,6,7} <= orders, "missing short or boundary order")
    print(f"{cases} projections, {components_seen} components, {edges} edges checked.")
    for mistake,expected in [({"wrong_order":True},"wrong component size"),
                             ({"omit":True},"cyclic matching differs")]:
        try:
            compare(10,3,0,2,**mistake)
        except AssertionError as err:
            require(str(err)==expected, "unexpected reason for rejection")
            print("Rejected control:", err)
        else:
            raise AssertionError("accepted a faulty decomposition")
