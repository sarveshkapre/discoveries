"""Check the layered family directly from axis lines in the modular grid.

The test builds geometric lines first. It never uses an entropy optimizer.
It checks hypotheses of each information charge, including both end cases.
"""
from collections import Counter, defaultdict
from itertools import product, combinations
from finite import require


def check(r, d, h, fault=None):
    points = defaultdict(dict)
    buckets = defaultdict(set)
    for point in product(range(h), repeat=d):
        color = sum(point) % h
        if color >= r:
            continue
        points[color][point[1:]] = point
        for axis in range(d):
            buckets[axis, point[:axis]+point[axis+1:]].add(point)
    size = h**(d-1)
    require(len(buckets) == d*size, 'wrong number of lines')
    edges = list(buckets.values())
    if fault == 'duplicate':
        edges[-1] = edges[0]
    degree = Counter()
    link = defaultdict(set)
    pairs = set()
    proj = defaultdict(lambda: defaultdict(set))
    for edge in edges:
        require(len(edge) == r and {sum(x) % h for x in edge} == set(range(r)), 'transversal')
        degree.update(edge)
        for a,b in combinations(sorted(edge), 2):
            require((a,b) not in pairs, 'repeated pair')
            pairs.add((a,b))
            link[a].add(b)
            link[b].add(a)
            for u,v in [(a,b),(b,a)]:
                proj[sum(u) % h, sum(v) % h][v[1:]].add(u[1:])
    require(len(degree) == r*size and set(degree.values()) == {d}, 'regularity')
    reach = set()
    stack = [next(iter(degree))]
    while stack:
        a = stack.pop()
        if a not in reach:
            reach.add(a)
            stack.extend(link[a]-reach)
    require(len(reach) == r*size, 'disconnected')
    steps = 0
    for (i,j), adj in proj.items():
        delta = (j-i) % h
        addresses = points[i].keys()
        def plus(a, t, sign=1):
            return a[:t] + ((a[t]+sign*delta) % h,) + a[t+1:]
        def back(a):
            return plus(a, d-2, -1)
        # Enumerate the current and preceding layers by their common suffix.
        def window(a, k):
            return {v+stem[k:] for stem in (a,back(a)) for v in product(range(h),repeat=k)}
        # Verify all changes of side information using actual incidences.
        for a in addresses:
            p = set()
            for axis in range(d-1):
                b = a if not axis else plus(a,axis-1)
                q = window(b,axis-1) if axis else {back(b)}
                if fault == 'no witness' and axis == 0:
                    q = set()
                new = window(a,axis)
                require(new == window(b,axis), 'different new sets')
                require(a in adj[b] and not adj[b] & p and adj[b] & q, 'charge')
                require((p|q) <= new-{a} and a in new, 'not nested')
                p = new-{a}
                steps += 1
            terminal = plus(a,d-2)
            require(adj[terminal] & (p|{a}) == {a}, 'external witness')
            require(adj[a] & (p|{a}), 'no right completion')
        # The entire second class, conditional on fixed parts of the other
        # rays, can be permuted before the first person of class i.
        center = points[i][next(iter(addresses))]
        arms = [g-{center} for g in edges if center in g]
        require(sum(map(len,arms)) == len(set.union(*arms)) == d*(r-1), 'overlapping arms')
        require(len(adj) == size and min(map(len,adj.values())) == d, 'lost direction')
    print(f'r={r}, d={d}, h={h}   {len(degree)} people, {len(edges)} groups, {steps} charges')
    return steps


if __name__ == '__main__':
    total = 0
    for case in [(2,2,3), (2,3,3), (2,4,4), (3,2,5), (3,3,5),
                 (3,4,5), (3,5,5), (4,3,7), (4,4,8), (5,3,9), (6,3,11)]:
        total += check(*case)
    print(f'{total} matched steps in all.')
    for case,kind in [((3,3,4), None), ((2,4,3),'duplicate'), ((3,3,5),'no witness')]:
        try:
            check(*case, fault=kind)
        except AssertionError as ex:
            print('Rejected', kind or 'short modulus', ex)
        else:
            raise AssertionError(('accepted altered case',case,kind))
