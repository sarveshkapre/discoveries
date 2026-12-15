"""Independent positive rectangles and split/fooling checks on the near-flat feedback family."""

from itertools import combinations


def data(k):
    a,b,c,d = (1 << i for i in range(4))
    arms = [(1 << (4+2*i), 1 << (5+2*i)) for i in range(k-2)]
    E = [e for e,f in arms]
    F = [f for e,f in arms]
    groups = [([e,a|b], [f,c|d]) for e,f in arms] + [
        ([a],[b|d]+[b|f for f in F]),
        ([b],[a|d,c|d]+[a|f for f in F]),
        ([c],[b|d]+[d|e for e in E]),
        ([d],[a|b,b|c]+[c|e for e in E]),
    ]
    witnesses = [(1,10),(2,9),(3,8),(8,3),(9,2),(10,1),(4,24),(12,16),(16,12),(24,4)]
    for e,f in arms[1:]:
        witnesses.extend([(e,f),(f,e)])
    expected_words = {a|b|d,b|c|d}
    for e,f in arms:
        expected_words.update([e|f, a|b|f, c|d|e])

    def value(word):
        # Use the two original cyclic equations, starting at their least state.
        left = right = False
        while True:
            pair = (bool((word & a or right) and word & b),
                    bool((word & c or left) and word & d))
            if pair == (left,right):
                break
            left,right = pair
        return any((word & e or left) and (word & f or right) for e,f in arms)
    return groups,witnesses,expected_words,value


def main():
    splits = edges = crosses = cells = 0
    for k in range(3,12):
        groups,witnesses,minimal,value = data(k)
        assert len(groups)==k+2 and len(witnesses)==2*k+4
        for l,r in groups:
            assert all(value(a|b) for a in l for b in r)
        for w in minimal:
            a = (w-1)&w
            while a:
                b = w^a
                assert any((a in l and b in r) or (a in r and b in l) for l,r in groups)
                a = (a-1)&w
                splits += 1
        for a,b in witnesses:
            assert value(a|b) and not value(a) and not value(b)
            edges += 1
        for (a,b),(c,d) in combinations(witnesses,2):
            assert not (value(a|d) and value(c|b))
            crosses += 1
        if k<=5:
            n = 1 << (2*k)
            good = [value(x) for x in range(n)]
            minima = {x for x in range(n) if good[x] and
                      all(not good[x ^ (1<<j)] for j in range(2*k) if x >> j & 1)}
            assert minima == minimal
            full = (1<<n)-1
            position = [1<<i for i in range(n)]
            free = sum(position[i] for i in range(n) if good[i])
            rows = [full if good[i] else free for i in range(n)]
            for left,right in groups:
                l = sum(position[i] for i in range(n) if not good[i] and any(i&v==v for v in left))
                r = sum(position[i] for i in range(n) if not good[i] and any(i&v==v for v in right))
                assert not l&r
                for i,bit in enumerate(position):
                    if l&bit: rows[i] |= r
                    if r&bit: rows[i] |= l
            for i in range(n):
                assert rows[i] == sum(position[j] for j in range(n) if good[i|j])
            cells += n*n
    print("budgets 3 through 11, oriented minimal splits",splits,"positive witnesses",edges,
          "incompatible pairs",crosses)
    print("full universal cells directly evaluated at budgets 3 through 5",cells)
    _,_,_,value = data(3)
    codes = [1,2,4,8,16,25,26,38,42,45]
    pairs = [(1,26),(2,45),(4,25),(8,38),(16,42)]
    positive = pairs+[(b,a) for a,b in pairs]
    negative = [(1,2),(2,38),(8,42),(25,1),(26,26),(45,45)]
    rows = [sum(int(bool(value(a|b)))<<i for i,b in enumerate(codes)) for a in codes]
    assert rows == [448,544,352,128,896,966,933,889,757,498]
    for color,positions in ((True,positive),(False,negative)):
        for a,b in positions:
            assert a in codes and b in codes and bool(value(a|b)) == color
        for (a,b),(c,d) in combinations(positions,2):
            assert bool(value(a|d)) != color or bool(value(c|b)) != color
    print("ten by ten symmetric restriction", rows, "positive fooling",len(positive),
          "negative fooling",len(negative))


if __name__ == "__main__":
    main()
