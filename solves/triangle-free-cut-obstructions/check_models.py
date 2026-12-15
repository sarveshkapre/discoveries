"""Check all minimum deletion sets and their marked endpoint graphs."""
import json
from itertools import combinations
from pathlib import Path


def induced(edges, vertices):
    return {e for e in edges if all(v in vertices for v in e)}


def marked_graph(edges, marked):
    vertices = sorted({v for e in edges for v in e})
    return {v:{u:1+int(tuple(sorted((u,v))) in marked) for u in vertices
               if tuple(sorted((u,v))) in edges} for v in vertices}


def isomorphisms(g, h):
    pattern = lambda ns: sorted(ns.values())
    order = sorted(g, key=lambda v:-len(g[v]))
    match = {}
    def extend(i):
        if i == len(order):
            return 1
        v = order[i]
        count = 0
        for w in h:
            if w in match.values() or pattern(g[v]) != pattern(h[w]):
                continue
            if any(g[v].get(u) != h[w].get(z) for u,z in match.items()):
                continue
            match[v] = w
            count += extend(i+1)
            del match[v]
        return count
    return extend(0)


def cutsets(n, edges):
    by_mask = [frozenset((u,v) for u,v in edges if ((s>>u) & 1)==((s>>v) & 1))
               for s in range(1<<(n-1))]
    cost = min(map(len,by_mask))
    return {s for s in by_mask if len(s)==cost}


def connected(block, edges):
    marked = {next(iter(block))}
    while True:
        new = marked.union({v for u,v in edges if u in marked and v in block},
                           {u for u,v in edges if v in marked and u in block})
        if len(marked)==len(new):
            return new==block
        marked = new


def clique_model(blocks, edges):
    blocks = list(map(set,blocks))
    return (all(blocks) and sum(map(len,blocks))==len(set.union(*blocks))
            and all(connected(b,edges) for b in blocks)
            and all(any((u in a and v in b) or (v in a and u in b) for u,v in edges)
                    for a,b in combinations(blocks,2)))


def contains_clique_minor(n, edges, k):
    # Any minor model in a connected graph can grow its branches to cover all vertices.
    def partitions(i, parts):
        if len(parts)+n-i<k:
            return False
        if i==n:
            return len(parts)==k and clique_model(parts,edges)
        for block in parts:
            block.add(i)
            if partitions(i+1,parts): return True
            block.remove(i)
        return len(parts)<k and partitions(i+1,[*parts,{i}])
    assert connected(set(range(n)),edges)
    return partitions(0,[])


def main():
    g,w = [json.loads(Path(__file__).with_name(name+".json").read_bytes())
           for name in ("grotzsch","wagner_endpoint_obstruction")]
    ge,we = ({tuple(e) for e in c["edges"]} for c in (g,w))
    marked = {tuple(e) for e in w["marked_defect_edges"]}
    wmodel = marked_graph(we,marked)
    for c,edges in [(g,ge),(w,we)]:
        graph = marked_graph(edges,set())
        assert isomorphisms(graph,graph) == c["automorphism_group_order"]
        assert tuple(sorted(len(ns) for ns in graph.values())) == tuple(sorted(c["degree_sequence"]))
        assert all(not (set(graph[u]) & set(graph[v])) for u,v in edges)
        cut = frozenset(map(tuple,c["bipartization_edges"]))
        assert cut in cutsets(c["n"],edges)
        assert all(c["coloring"][u]!=c["coloring"][v] for u,v in edges)
    cuts = cutsets(g["n"],ge)
    saved = {frozenset(map(tuple,s)) for s in g["all_minimum_bipartization_edge_sets"]}
    assert cuts == saved and len(cuts) == g["number_of_minimum_bipartizations"] == 5
    for s in cuts:
        endpoints = {v for e in s for v in e}
        assert isomorphisms(marked_graph(induced(ge,endpoints),s),wmodel)>0
    for k in (4,5):
        assert clique_model(g[f"K{k}_minor_model"],ge) and g[f"contains_K{k}_minor"]
        assert contains_clique_minor(w["n"],we,k) == w[f"contains_K{k}_minor"]
    print("The five distinct minimum Grötzsch deletion sets each induce the marked Wagner graph.")
    print("Grötzsch and Wagner have 10 and 16 automorphisms, respectively. Both have a K4 minor.")
    print("The Grötzsch K5 model is valid. No partition of Wagner into five connected branches gives K5.")


if __name__=="__main__":
    main()
