"""Independent truth tables, color-free covers, and near-maximum Boolean rank."""
from itertools import combinations, product
from math import comb


def cycle_truth(word, slots):
    a, b, c, d = [bool(word & (1 << j)) for j in range(4)]
    g = h = False
    for _ in range(3):
        g, h = (a or h) and b, (c or g) and d
    return any((bool(word & x) or g and left_g or h and left_h)
               and (bool(word & y) or g and not left_g or h and not left_h)
               for x, y, left_g, left_h in slots)


def terms_for(slots):
    # A resident g can join the opposite arm at each output, and likewise h.
    terms = {11, 14}
    for x, y, left_g, left_h in slots:
        terms.update([x|y, 3|(y if left_g else x), 12|(y if left_h else x)])
    return sorted(terms)


def ports(word, slots):
    a, b, c, d = [bool(word & (1 << j)) for j in range(4)]
    p, q = a and b, c and d
    many_p = d or any(word & (y if lg else x) for x,y,lg,lh in slots)
    many_q = b or any(word & (y if lh else x) for x,y,lg,lh in slots)
    bicliques = [(a, b and many_p), (b, a and many_p or q),
                 (c, d and many_q), (d, c and many_q or p)]
    for x, y, lg, lh in slots:
        bicliques.append((bool(word & x) or p and lg or q and lh,
                          bool(word & y) or p and not lg or q and not lh))
    return (sum(1 << i for i,(l,r) in enumerate(bicliques) if l),
            sum(1 << i for i,(l,r) in enumerate(bicliques) if r))


def ordinary(word, slots):
    a, b, c, d = [bool(word & (1 << j)) for j in range(4)]
    # k+1 gates, ordered by data dependency.
    p = a and b
    q = d and (c or p)
    joint = b and q
    return joint or any((bool(word & x) or p and lg or q and lh)
                        and (bool(word & y) or p and not lg or q and not lh)
                        for x,y,lg,lh in slots)


def check_mixed(k, same):
    # First output reads g on its left and h on its right. Any remaining
    # output, up to swapping raw arms, is determined by whether its reads coincide.
    slots = [(1<<(2*i), 2<<(2*i), True, s) for i,s in enumerate(same,2)]
    size = 1 << (2*k)
    terms = terms_for(slots)
    table = [any(w&t == t for t in terms) for w in range(size)]
    assert all(cycle_truth(w,slots) == table[w] == ordinary(w,slots) for w in range(size))
    maximal = [w for w in range(size) if not table[w] and
               all(table[w | (1<<j)] for j in range(2*k) if not w >> j & 1)]
    assert len(maximal) == (1<<k)-2
    assert all(table[u|v] for u,v in combinations(maximal,2))
    undirected = [(32,16),(2,33),(1,34),(8,20),(4,24)]
    undirected += [(x,y) for x,y,_,_ in slots[1:]]
    edges = undirected + [(v,u) for u,v in undirected]
    assert len(edges) == 2*k+4
    assert all(not table[u] and not table[v] and table[u|v] for u,v in edges)
    assert all(not (table[u|y] and table[v|x]) for (u,v),(x,y) in combinations(edges,2))
    # All subsets of every minimal term show how the covers handle split raw inputs.
    points = range(size) if k <= 4 else sorted({w&t for w in range(size) for t in terms})
    false = [(w,*ports(w,slots)) for w in points if not table[w]]
    for u,l,r in false:
        assert not l&r
        for v,m,n in false:
            assert table[u|v] == bool(l&n or r&m)


def closure_cuts(wiring, outputs):
    k=len(wiring)
    cuts = {}
    for choices in product((0,1), repeat=k):
        live=outputs
        for _ in range(k):
            for i in range(k):
                if live >> i & 1:
                    live |= wiring[i][choices[i]]
        key = tuple(choices[i] if live >> i & 1 else -1 for i in range(k))
        cuts[key] = cuts.get(key,0)+1
    return cuts


def acyclic_diagrams(k):
    for wires in product(*(range(1<<i) for i in range(k) for p in (0,1))):
        yield list(zip(wires[::2],wires[1::2]))


def check_ordinary_classes(k):
    counts = [0,0,0]
    for wires in acyclic_diagrams(k):
        for outputs in range(1,1<<k):
            cuts=closure_cuts(wires,outputs)
            delta=(1<<k)-len(cuts)
            if delta>2: continue
            counts[delta]+=1
            short = [key for key,sz in cuts.items() if sz>1]
            assert len(short)==delta
            if short:
                assert all(s.count(-1)==1 and s.index(-1)==short[0].index(-1) for s in short)
            if delta==2:
                assert sum(a!=b for a,b in zip(*short))==1
    return counts


if __name__ == '__main__':
    for k in range(3,8):
        for n_same in range(k-2):
            check_mixed(k, (False,)*(k-2-n_same) + (True,)*n_same)
        print('all',k-2,'mixed classes at k=',k,'passed independent LFP, ordinary, rank, fooling and cover checks', flush=True)
    for k in range(1,5):
        print('all ordered acyclic templates k=',k,'defects zero/one/two:',check_ordinary_classes(k),flush=True)
