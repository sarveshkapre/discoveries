"""Cross-check the opposite-path construction against connected vertex subsets.

A rooted shape is a sorted tuple of its child shapes. The path calculation
does not reroot the tree. The independent reference does reroot, at every
possible vertex of every nonempty connected subset.
"""
from functools import cache


@cache
def order(t):
    return 1+sum(map(order,t))


def grow(t):
    yield tuple(sorted((*t, ())))
    for i, branch in enumerate(t):
        for bigger in grow(branch):
            yield tuple(sorted((*t[:i], bigger, *t[i+1:])))


@cache
def hanging(t):
    """Off-path shapes at every position of every path starting at the root."""
    rows = {(t,)}
    for j, branch in enumerate(t):
        rest = t[:j] + t[j+1:]
        rows.update((rest,*tail) for tail in hanging(branch))
    return rows


@cache
def anywhere(t):
    paths = {}
    for seq in hanging(t):
        paths.setdefault(len(seq),set()).add(seq)
    for branch in t:
        for length, seqs in anywhere(branch).items():
            paths.setdefault(length,set()).update(seqs)
    return paths


@cache
def rooted(t, u):
    """Skip the first branch of t or match it to exactly one branch of u."""
    if not t or not u:
        return 1
    return max(rooted(t[1:],u),
               max(rooted(t[0],v)+rooted(t[1:],u[:j]+u[j+1:]) for j,v in enumerate(u)))


def path_rule(t,u):
    first,second = anywhere(t),anywhere(u)
    return max(sum(rooted(x,y) for x,y in zip(a,reversed(b)))
               for k in first.keys() & second.keys() for a in first[k] for b in second[k])


def reference(t):
    adj=[]
    def label(tree,parent=None):
        v=len(adj)
        adj.append(set())
        if parent is not None:
            adj[v].add(parent)
            adj[parent].add(v)
        for child in tree:
            label(child,v)
    label(t)
    n=len(adj)
    out=set()
    for m in range(1,1<<n):
        used={i for i in range(n) if m>>i & 1}
        if sum(len(adj[i] & used) for i in used) != 2*(m.bit_count()-1):
            continue
        def code(v,prev):
            return tuple(sorted(code(x,v) for x in adj[v] & used if x!=prev))
        out.add(min(code(i,None) for i in used))
    return out


def run():
    family={()}
    tested=0
    strict=0
    for n, size in enumerate((1,1,2,4,9,20,48,115),1):
        assert len(family)==size
        dictionary = {t:reference(t) for t in family}
        for t in family:
            for u in family:
                exact = max(map(order,dictionary[t] & dictionary[u]))
                assert path_rule(t,u) == exact
                if exact > max(rooted(a[0],b[0]) for a in anywhere(t)[1] for b in anywhere(u)[1]):
                    strict+=1
                tested+=1
        family={v for t in family for v in grow(t)}
    assert strict>0
    print(f'Opposite paths through size 8, {tested} ordered pairs of rooted shapes.')
    print(f'In {strict} cases every single downward match was too small.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    run()
