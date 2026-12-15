"""Checks by explicit tableaux and enumeration, separately from the prefix sweep."""
from itertools import permutations, combinations, product
from pathlib import Path
import random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from schedules import bound, solve, frontier, extremes, lift, suffix_barrier


def rank(w,i,q):
    return sum(x <= q for x in w[:i])


def table(w):
    return [tuple(sorted(w[:i])) for i in range(len(w)+1)]


def test(A,B):
    return all(a <= b for X,Y in zip(A,B,strict=True) for a,b in zip(X,Y,strict=True))


def certify(w,edges,ans):
    m = len(w[0])
    k = ans.cost
    # Sufficiency is tested on concrete extended words.
    ext = [lift(row,t,k) for row,t in zip(w,ans.times,strict=True)]
    assert all(sorted(a) == list(range(1,m+k+1)) for a in ext)
    tableaux = list(map(table,ext))
    assert all(test(tableaux[a],tableaux[b]) for a,b in edges)
    # A path proves necessity using only the displayed witness cuts.
    x,i,mark = ans.path[0]
    assert (i,mark) == (1,None)
    score = 1
    for y,j,q in ans.path[1:]:
        assert 1 <= j <= m
        if x == y:
            assert j == i+1 and q is None
            score += 1
        else:
            assert (x,y) in edges and 1 <= q <= m
            assert rank(w[x], i-1, q) < rank(w[y],j,q)
        x,i = y,j
    assert i == m and score == m+k


def check_pairs(m):
    W = list(permutations(range(1,m+1)))
    tabs = {v:table(v) for v in W}
    def insert(v,s):
        return v[:s-1] + (m+1,) + v[s-1:]
    def paired(v,s):
        r = list(insert(v,s))
        for j in range(s,len(r),2):
            r[j],r[j+1] = r[j+1],r[j]
        return tuple(r)
    places = range(1,m+2)
    starts = range(m+1,0,-2)
    prev = {(v,s):table(insert(v,s)) for v in W for s in places}
    sw = {(v,s):table(paired(v,s)) for v in W for s in starts}
    pairs = swaps = plain = failed = 0
    costs = {}
    for u,v in product(W,repeat=2):
        pairs += 1
        h,cuts = frontier(u,v)
        assert h[0] == 0 and h[-1] == m
        assert h == sorted(h)
        for j in range(1,m+1):
            i = h[j]
            assert all(rank(u,i,q) >= rank(v,j,q) for q in range(m+1))
            assert rank(u,i-1,cuts[j]) < rank(v,j,cuts[j])
        dist = max(i-j for j,i in enumerate(h))
        costs[u,v] = dist
        assert dist <= bound(m,1)
        assert (dist == 0) == test(tabs[u],tabs[v])
        bad = [j for j,i in enumerate(h) if i > j]
        for p,s in product(places,repeat=2):
            ok = dist <= 1 and s <= p and (not bad or (s <= bad[0] and p >= bad[-1]+2))
            assert test(prev[u,p],prev[v,s]) == ok
            plain += 1
        if not dist:
            b = suffix_barrier(u,v)
            for p,s in product(places,starts):
                assert test(prev[u,p],sw[v,s]) == (s <= p and b < p)
                swaps += 1
                failed += int(b >= p >= s)
    # The directed triangle inequality and one-bit potential.
    for u,v in costs:
        if m >= 3:
            flag = lambda w:int(w[0] == 1 or w[:2] == (2,1))
            assert costs[u,v] <= m-2+flag(v)-flag(u)
        assert all(costs[u,v] <= costs[u,r]+costs[r,v] for r in W)
    print(m, "pairs",pairs,"single",plain,"suffix",swaps,"eligible failures",failed)
    return pairs,plain,swaps,failed


def compare_all(m,k):
    W = list(permutations(range(1,m+1)))
    shapes = [(0,)+t for t in combinations(range(1,m+k+1),m)]
    ext = list(permutations(range(m+1,m+k+1)))
    tabs = {(u,t,z):table(lift(u,t,k,z)) for u in W for t in shapes for z in ext}
    checked = 0
    for u,v in product(W,repeat=2):
        h,_ = frontier(u,v)
        found = set()
        for a,b in product(shapes,repeat=2):
            predicted = all(a[h[j]] <= b[j] for j in range(1,m+1))
            if predicted:
                found.add((a,b))
            for z,z2 in product(ext,repeat=2):
                real = test(tabs[u,a,z],tabs[v,b,z2])
                assert (not real or predicted) and (z != z2 or real == predicted)
                checked += 1
        ans = solve([u,v],[(0,1)])
        certify([u,v],[(0,1)],ans)
        assert bool(found) == (ans.cost <= k)
        if found:
            early = tuple(map(tuple,ans.times))
            assert early in found
            assert all(all(x <= y for r,s in zip(early,f) for x,y in zip(r,s)) for f in found)
            if m <= 3:
                for x,y in product(found,repeat=2):
                    for op in (min,max):
                        assert tuple(tuple(map(op,r,s)) for r,s in zip(x,y)) in found
    print(m, "large", k, "placements with both orders varied",checked)


def triples(m=3,k=2):
    W = list(permutations(range(1,m+1)))
    shapes = [(0,)+t for t in combinations(range(1,m+k+1),m)]
    tabs = {(u,t):table(lift(u,t,k)) for u in W for t in shapes}
    A = {(u,v,a,b):test(tabs[u,a],tabs[v,b]) for u,v in product(W,repeat=2)
         for a,b in product(shapes,repeat=2)}
    for E in ([(0,1),(1,2)],[(0,1),(0,2)],[(0,2),(1,2)]):
        for w in product(W,repeat=3):
            ans = solve(w,E)
            certify(w,E,ans)
            S = [t for t in product(shapes,repeat=3)
                 if all(A[w[i],w[j],t[i],t[j]] for i,j in E)]
            assert bool(S) == (ans.cost <= k)
            if S:
                assert tuple(map(tuple,ans.times)) in S
                assert all(all(a <= b for r,s in zip(ans.times,t) for a,b in zip(r,s)) for t in S)
    print("Three-word placements",3*len(W)**3*len(shapes)**3)


def chain_max(m,L):
    # Independent extremization over all word sequences. For each ending word
    # and each old letter index keep the largest possible earliest time.
    W = list(permutations(range(1,m+1)))
    X = {u:tuple(tuple(i for i,x in enumerate(u,1) if x <= q)
                for q in range(1,m+1)) for u in W}
    times = {u:list(range(m+1)) for u in W}
    for step in range(1,L+1):
        # To supply the rth small letter at cut q in the new word, the
        # previous word must already have supplied its own rth such letter.
        ar = [[max(times[u][X[u][q][r]] for u in W) for r in range(q+1)] for q in range(m)]
        for v in W:
            d = list(range(m+1))
            for q,row in enumerate(X[v]):
                for r,b in enumerate(row):
                    d[b] = max(d[b],ar[q][r])
            for j in range(1,m+1):
                d[j] = max(d[j-1]+1,d[j])
            times[v] = d
        assert max(t[-1] for t in times.values()) == m+bound(m,step)
    print("Maximum verified through length", L, "at size",m)


def check_graphs():
    counts = 0
    for m in range(1,16):
        for length in range(23):
            E = [(i,i+1) for i in range(length)]
            w = extremes(m,length)
            a = solve(w,E)
            assert a.cost == bound(m,length)
            certify(w,E,a)
            counts += 1
    print("Sharp chains verified",counts)
    rnd = random.Random(1979)
    for _ in range(100):
        m = rnd.randint(3,26)
        n = rnd.randint(3,12)
        words = [rnd.sample(range(1,m+1),m) for _ in range(n)]
        E = [(i,j) for i,j in combinations(range(n),2) if rnd.random() < 0.35]
        ans = solve(words,E)
        certify(words,E,ans)
        levels = [0]*n
        for i,j in E:
            levels[j] = max(levels[j],1+levels[i])
        assert ans.cost <= bound(m,max(levels))
    print("Other acyclic comparison graphs verified",100)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    p = [check_pairs(m) for m in range(1,6)]
    print("Pair totals",tuple(map(sum,zip(*p))))
    for m in range(1,5):
        compare_all(m,2)
    compare_all(3,3)
    triples()
    for m in range(1,8):
        chain_max(m,16)
    check_graphs()
