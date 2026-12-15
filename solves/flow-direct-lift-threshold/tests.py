"""Additional checks of the flow constructions. No third-party dependencies."""
import examples as ex


def routes(g, removed, demand):
    """Find demand edge-disjoint paths from vertex zero to every other vertex."""
    adj = [set() for _ in g.kind]
    for x, y, _ in g.edges[removed:]:
        adj[x].add(y)
        adj[y].add(x)
    for dst in range(1, len(adj)):
        used = set()
        for _ in range(demand):
            q, par = [0], {0: None}
            for x in q:
                if dst in par:
                    break
                for y in adj[x]:
                    if y not in par and (x, y) not in used:
                        par[y] = x
                        q.append(y)
            if dst not in par:
                return False
            v = dst
            while v:
                u = par[v]
                if (v, u) in used:
                    used.remove((v, u))
                else:
                    used.add((u, v))
                v = u
    return True


def check_routes():
    runs = 0
    for k in range(6, 11):
        for c in range(3, k - 2):
            for t, s in [(3, 1), (7, 0), (2, 4), (10, 3)]:
                g = ex.bipartite(k, c, t, s)
                assert routes(g, 0, t) and routes(g, g.n, s)
                runs += 1
    # Here X has 18 cycle edges leaving and entering, and two more off-cycle.
    g = ex.bipartite(7, 3, 20, 0)
    assert routes(g, 0, 20)
    assert not routes(g, 0, 21)
    assert routes(g, g.n, 2) and not routes(g, g.n, 3)
    print(runs, 'two-level tests by augmenting paths')
    print('k=7 c=3 t=20 s=0 has minimum cut 20 and off-cycle minimum cut 2')


def negative():
    for fault in range(5):
        g = ex.cubic(7, 3)
        if fault == 0:
            g.edges[1] = (1, 2, 0)
        elif fault == 1:
            g.edges.append(g.edges[0])
        elif fault == 2:
            g.rotation[0] = g.rotation[0][::-1]
        elif fault == 3:
            g.edges.append((0, 3, 1))
        else:
            g.kind[1] = 2
        try:
            ex.check(g)
        except AssertionError:
            continue
        raise AssertionError(f'unexpected acceptance of fault {fault}')
    print('Rejected all five changes to labels, edges, rotation or cut membership')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    check_routes()
    negative()
