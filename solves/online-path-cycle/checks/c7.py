"""Online C7. Each row acts on (four secret symbols, 49 independent pads) over F_67.
The dealer can sample all symbols before the first person arrives.
"""
from collections import Counter

P = 67
N = 53


def basis(i):
    return tuple(int(i == j) for j in range(N))


def add(x, y):
    return tuple((a + b) % P for a, b in zip(x, y))


def sub(x, y):
    return tuple((a - b) % P for a, b in zip(x, y))


def form(t):
    """Coefficients of the evaluation of the secret cubic at t."""
    return tuple(pow(t, j, P) for j in range(4)) + (0,) * 49


def pad(row):
    """Index of the single pad in an ordinary row."""
    support = [i for i in range(4, N) if row[i]]
    assert len(support) == 1 and row[support[0]] == 1
    return support[0]


def edge(h, a, b):
    assert a != b
    return bool(h[max(a, b)] >> min(a, b) & 1)


def matching(h):
    return len(h) >= 4 and all(
        sum(edge(h, i, j) for j in range(4) if i != j) == 1 for i in range(4)
    )


def mate(h, a):
    return next(b for b in range(4) if b != a and edge(h, a, b))


def neighbors(h, i):
    return [j for j in range(i) if edge(h, i, j)]


def pick(X, a, *others):
    """At a, select rows whose holders among the first four are exactly a and others."""
    tags = {pad(r) for r in X[a]}
    for j in range(4):
        if j != a:
            other = {pad(r) for r in X[j]}
            tags = tags & other if j in others else tags - other
    return [next(r for r in X[a] if pad(r) == t) for t in sorted(tags)]


def one(X, a, *others):
    row, = pick(X, a, *others)
    return row


def requests(h, masks):
    """Yield an exact holder set and the number of pads to use from it."""
    i = len(h) - 1
    adj = [[b for b in range(i) if b != a and edge(h, a, b)] for a in range(i)]
    parents = neighbors(h, i)
    stock = Counter(masks.values())
    if len(parents) == 2:
        yield h[-1], 1  # One common pad supplies a value to both links.
    for a in parents:
        k = 4 - int(len(parents) == 2)
        if adj[a]:
            b, = adj[a]
            use = max(2, k - stock[1 << a])
            yield (1 << a) | (1 << b), use
            k -= use
        if k:
            yield 1 << a, k
    if len(parents) < 2:
        # Reserve one pad with each endpoint in an untouched component.
        touched = set(parents)
        for _ in range(i):
            touched.update({b for a in touched for b in adj[a]})
        for a in range(i):
            if a not in touched and len(adj[a]) <= 1:
                yield 1 << a, 1


def first_five(h, X):
    if len(h)==5 and matching(h):
        n = neighbors(h,4)
        if len(n)==2:
            a,d=n
            b,c=mate(h,a),mate(h,d)
            return [add(one(X,a,d),form(53)),add(one(X,a),form(54)),
                    add(one(X,d),form(55)),*pick(X,b,a)[:2],*pick(X,c,d)[:2]]
        d,=n
        c=mate(h,d)
        a,b=[j for j in range(4) if j not in (c,d)]
        U,V=pick(X,a,b),pick(X,b,a)
        return [add(one(X,a,d),U[0]),sub(one(X,b,d),V[0]),
                add(one(X,d),form(53)),*pick(X,c,d)[:2],basis(37),basis(38)]
    masks, seen = {}, {}
    i=len(X)
    for a, old_share in enumerate(X):
        for row in old_share:
            t = pad(row)
            masks[t] = masks.get(t, 0) | (1 << a)
            seen[a, t] = row
    rows = []
    for mask, count in requests(h, masks):
        assert count > 0
        choices = sorted(t for t in masks if masks[t] == mask)
        assert len(choices) >= count
        for t in choices[:count]:
            candidates = []
            for a in range(i):
                if mask >> a & 1:
                    row = seen[a, t]
                    versions = (basis(t), add(basis(t), form(t)))
                    side = versions.index(row)
                    candidates.append(versions[side ^ int(edge(h, i, a))])
            chosen, = set(candidates)
            rows.append(chosen)
    assert len({pad(r) for r in rows}) == len(rows)
    return rows


def special(h,X):
    n=neighbors(h,4)
    if len(n)==2:
        b,=neighbors(h,5)
        a=mate(h,b)
        d,=[i for i in n if i!=a]
        c=mate(h,d)
        if len(h)==6:
            return [add(add(one(X,b,c),one(X,b,d)),form(56)),add(one(X,b),form(57)),
                    *pick(X,a,b)[2:],one(X,c),basis(44),basis(45)]
        return [add(one(X,c),form(58)),add(add(one(X,a,c),one(X,b,c)),form(59)),
                *pick(X,d,c)[2:],one(X,b),add(X[5][5],form(60)),add(X[5][6],form(61))]
    d,=n
    c=mate(h,d)
    joined=neighbors(h,5)
    t,=[i for i in joined if i not in (c,4)]
    other=mate(h,t)
    a,b=(t,other) if c in joined else (other,t)
    U,V=pick(X,a,b),pick(X,b,a)
    if (len(h)==6)==(c in joined):
        return [add(one(X,a,c),form(54)),add(one(X,a),form(55)),V[1],V[3],
                add(one(X,c),form(56)),*pick(X,d,c)[2:]]
    mix=sub(one(X,b,d),U[0]) if a<b else add(one(X,b,d),U[0])
    return [mix,add(one(X,b,c),U[1]),U[2],add(one(X,b),form(57)),
            one(X,d),add(X[4][5],form(58)),add(X[4][6],form(59))]


def ordinary(h,X):
    """After five arrivals the sixth person's neighbors force the entire cycle."""
    adj=[[b for b in range(5) if b!=a and edge(h,a,b)] for a in range(5)]
    ends=[a for a in range(5) if len(adj[a])<2]
    holders={}
    for a,share in enumerate(X[:5]):
        for row in share:holders.setdefault(pad(row),{})[a]=row
    def tags(*vs):
        return sorted(j for j,d in holders.items() if set(d)==set(vs))
    def linked(a,b):
        j,=tags(a,b)
        assert holders[j][a]==holders[j][b]
        return holders[j][a]
    def take(a,k,skip=0):
        # Return opposite versions. Private first, then available incident rows.
        private=tags(a)[skip:]
        rows=[add(basis(j),form(j)) for j in private[:k]]
        if len(rows)<k:
            b,=adj[a]
            rows.extend(holders[j][b] for j in tags(a,b)[:k-len(rows)])
        assert len(rows)==k
        return rows
    joined=neighbors(h,5)
    if len(joined)==1:
        b,=joined
        c,=[a for a in ends if a!=b]
        common=basis(tags(c)[0])
        if len(h)==6:
            return [*take(b,4),common,basis(44),basis(45)]
        return [add(common,form(53)),*take(c,3,1),basis(tags(b)[0]),
                add(X[5][5],form(54)),add(X[5][6],form(55))]
    if len(ends)==3:
        z,=[a for a in ends if not adj[a]]
        a,=[a for a in ends if a!=z and (a in joined)==(len(h)==6)]
        return [add(linked(z,a),form(53+len(h))),*take(z,3),*take(a,3)]
    assert len(ends)==4
    a,b=[v for v in ends if adj[v][0] in ends]
    c,e=[v for v in ends if v not in (a,b)]
    m,=adj[c]
    if (a in joined)!=(len(h)==6):a,b=b,a
    if (c in joined)!=(len(h)==6):c,e=e,c
    row=basis(tags(a)[0]) if tags(a) else add(linked(a,m),linked(a,e))
    start=0 if a<b else 2
    return [add(linked(a,c),form(53+len(h))),add(row,form(56+len(h))),
            *(holders[j][b] for j in tags(a,b)[start:start+2]),*take(c,3)]


def next_share(h,X):
    i=len(X)
    assert i+1==len(h) and i<7
    rows=first_five(h,X) if i<5 else special(h,X) if matching(h) else ordinary(h,X)
    assert len(rows)<=7
    return tuple(rows+[basis(4+7*i+j) for j in range(len(rows),7)])
