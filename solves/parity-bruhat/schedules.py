"""Exact schedules for Bruhat comparisons, using only the Python standard library.

Words use symbols 1..m. The directed edges are given in a topological order
of the vertices, numbered from zero. Old positions in the returned tables
start at one. Column zero is a dummy. Column entries are absolute times.
"""
from dataclasses import dataclass


class MinTree:
    """Suffix additions, with a cut witnessing the global minimum."""
    def __init__(self, m):
        n = 1
        while n < m:
            n *= 2
        self.n = n
        self.m = m
        self.low = [0]*(2*n)
        self.lazy = [0]*(2*n)
        # Unused leaves have distance greater than any rank imbalance.
        for j in range(m, n):
            self.low[n+j] = 2*m+1
        for j in range(n-1, 0, -1):
            self.low[j] = min(self.low[2*j], self.low[2*j+1])

    def add(self, start, step):
        assert 1 <= start <= self.m
        i = self.n + start-1
        self.low[i] += step
        while i > 1:
            if i % 2 == 0:
                self.lazy[i+1] += step
                self.low[i+1] += step
            i //= 2
            self.low[i] = self.lazy[i] + min(self.low[2*i], self.low[2*i+1])

    def cut(self):
        i = 1
        while i < self.n:
            i = 2*i + int(self.low[2*i+1] < self.low[2*i])
        assert 1 <= i-self.n+1 <= self.m
        return i-self.n+1


def frontier(u, v):
    """First sufficient prefix i for each right prefix j; also a cut failing at i-1."""
    m = len(u)
    assert m == len(v) and sorted(u) == sorted(v) == list(range(1,m+1))
    tree = MinTree(m)
    h, witness = [0], [None]
    i = 0
    last = None
    for j, b in enumerate(v, 1):
        tree.add(b, -1)
        while tree.low[1] < 0:
            last = tree.cut()
            tree.add(u[i], 1)
            i += 1
        # A previous obstruction at i-1 persists as j increases.
        assert i >= j and last is not None
        h.append(i)
        witness.append(last)
    return h, witness


@dataclass
class Answer:
    cost: int
    times: list
    # A path of tight events certifying the lower bound. Each entry is
    # (word ID, old position, cut for an incoming cross edge or None).
    path: list


def solve(words, edges):
    """Return the minimum common number of new letters and an optimal schedule."""
    assert words and words[0]
    m = len(words[0])
    n = len(words)
    pred = [[] for _ in words]
    for x,y in edges:
        assert 0 <= x < y < n
        pred[y].append(x)
    times = [[0]*(m+1) for _ in words]
    links = [[None]*(m+1) for _ in words]
    for y,v in enumerate(words):
        assert sorted(v) == list(range(1,m+1))
        # Relax incoming edges, then propagate along the old word.
        for x in pred[y]:
            h, cuts = frontier(words[x],v)
            for j in range(1,m+1):
                i = h[j]
                if times[x][i] > times[y][j]:
                    times[y][j] = times[x][i]
                    links[y][j] = x,i,cuts[j]
        for j in range(1,m+1):
            if times[y][j-1] + 1 >= times[y][j]:
                times[y][j] = times[y][j-1] + 1
                links[y][j] = (y,j-1,None) if j > 1 else None
    y = max(range(n), key=lambda v: times[v][m])
    j = m
    cost = times[y][m]-m
    path = []
    while True:
        link = links[y][j]
        path.append((y,j,link[2] if link is not None else None))
        if link is None:
            break
        y,j = link[:2]
    return Answer(cost,times,path[::-1])


def lift(word, where, k, extra=None):
    """Merge a fixed order of the fresh values at the unoccupied positions."""
    m = len(word)
    if extra is None:
        extra = list(range(m+1,m+k+1))
    assert sorted(extra) == list(range(m+1,m+k+1))
    assert len(where) == m+1 and where[0] == 0 and where[m] <= m+k
    assert all(a < b for a,b in zip(where,where[1:]))
    old = dict(zip(where[1:],word))
    rest = iter(extra)
    return tuple(old[t] if t in old else next(rest) for t in range(1,m+k+1))


def suffix_barrier(u,v):
    """The largest forbidden right endpoint, for an already comparable pair."""
    m = len(u)
    assert m == len(v) and sorted(u) == sorted(v) == list(range(1,m+1))
    delta = [0]*(m+1)
    bad = 0
    for t,(a,b) in enumerate(zip(u,v),1):
        if t >= 2 and (m-t) % 2 == 0:
            if 0 in delta[b:v[t-2]]:
                bad = t
        for q in range(1,m+1):
            delta[q] += int(a <= q) - int(b <= q)
            assert delta[q] >= 0
    return bad


def extremes(m, length):
    """Words on a chain of the specified number of comparisons."""
    assert m >= 1 and length >= 0
    if m == 1:
        return [(1,)] * (length+1)
    if m == 2:
        return [(2,1) if i % 2 == 0 else (1,2) for i in range(length+1)]
    u = tuple(range(2,m+1)) + (1,)
    v = (1,) + tuple(range(4,m+1)) + (2,3)
    chain = [u if i % 2 == 0 else v for i in range(length+1)]
    if length > 0 and length % 2 == 0:
        chain[-2:] = [(1,)+tuple(range(3,m+1))+(2,),tuple(range(1,m+1))]
    return chain


def bound(m, length):
    if m == 1 or length == 0:
        return 0
    if m == 2:
        return (length+1)//2
    return length*(m-2)+1


if __name__ == "__main__":
    w = extremes(4, 3)
    a = solve(w, [(0,1),(1,2),(2,3)])
    print("Minimum added per word", a.cost)
    print("Witness path", a.path)
    for word, times in zip(w,a.times,strict=True):
        print(word, "->", lift(word,times,a.cost))
