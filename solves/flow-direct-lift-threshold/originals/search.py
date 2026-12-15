"""Exact pilot for Esperet et al., arXiv:2512.17342v4 Problem 2.6.

Use a fundamental cycle basis to enumerate flows, then test every simple
cycle move over either Z or Z/k. Edges are indexed, including parallel edges.
"""

import argparse
from itertools import combinations, product


def cycles(n, edges):
    adjacency = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adjacency[u].append((v, i, 1))
        adjacency[v].append((u, i, -1))

    def walk(start, current, visited, path, used):
        for vertex, edge, sign in adjacency[current]:
            if edge in used:
                continue
            if vertex == start and path:
                if path[0][0] < edge:
                    yield (*path, (edge, sign))
            elif vertex > start and vertex not in visited:
                yield from walk(start, vertex, visited | {vertex},
                                (*path, (edge, sign)), used | {edge})

    return [c for v in range(n) for c in walk(v, v, {v}, (), set())]


def basis(n, edges, all_cycles):
    components = list(range(n))
    layout = set()
    chords = []
    for i, (u, v) in enumerate(edges):
        if components[u] == components[v]:
            chords.append(i)
        else:
            old, new = components[u], components[v]
            components = [new if label == old else label for label in components]
            layout.add(i)

    def generator(chord):
        cycle = next(c for c in all_cycles
                     if {i for i, _ in c} - layout == {chord})
        scale = dict(cycle)[chord]
        return [(i, scale * sign) for i, sign in cycle]

    return [generator(chord) for chord in chords]


def flow_graph(k, m, generators, all_cycles, modular):
    values = list(range(1, k))
    if not modular:
        values += range(1 - k, 0)
    allowed = set(values)
    states = set()
    for coefficients in product(values, repeat=len(generators)):
        flow = [0] * m
        for value, generator in zip(coefficients, generators):
            for edge, sign in generator:
                flow[edge] += value * sign
        if modular:
            flow = [x % k for x in flow]
        if all(x in allowed for x in flow):
            states.add(tuple(flow))

    edges_between_residues = set()
    components = 0
    unvisited = states.copy()
    while unvisited:
        components += 1
        pending = [unvisited.pop()]
        while pending:
            source = pending.pop()
            source_residue = tuple(x % k for x in source)
            for cycle in all_cycles:
                first, sign = cycle[0]
                for target_value in values:
                    delta = (target_value - source[first]) * sign
                    if delta == 0:
                        continue
                    neighbor = list(source)
                    for edge, direction in cycle:
                        y = source[edge] + direction * delta
                        if modular:
                            y %= k
                        if y not in allowed:
                            break
                        neighbor[edge] = y
                    else:
                        target = tuple(neighbor)
                        assert target in states
                        if target in unvisited:
                            pending.append(target)
                            unvisited.remove(target)
                        target_residue = tuple(x % k for x in target)
                        if source_residue != target_residue:
                            edges_between_residues.add(tuple(sorted((source_residue, target_residue))))
    return len(states), components, edges_between_residues


def graph_cases(n, max_multiplicity, max_rank):
    pairs = list(combinations(range(n), 2))
    for multiplicities in product(range(max_multiplicity + 1), repeat=len(pairs)):
        edge_count = sum(multiplicities)
        if not n <= edge_count <= n - 1 + max_rank:
            continue
        edges = [edge for edge, count in zip(pairs, multiplicities) for _ in range(count)]
        degree = [sum(v in edge for edge in edges) for v in range(n)]
        if min(degree) < 2:
            continue
        reached = {0}
        for _ in range(n):
            for u, v in edges:
                if u in reached or v in reached:
                    reached.update((u, v))
        if len(reached) == n:
            yield edges


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vertices', type=int, required=True)
    parser.add_argument('--multiplicity', type=int, default=1)
    parser.add_argument('--rank', type=int, default=4)
    parser.add_argument('--moduli', type=int, nargs='+', default=[3, 4, 5])
    options = parser.parse_args()
    tested = nonempty = incomplete_lifts = 0
    for edges in graph_cases(options.vertices, options.multiplicity, options.rank):
        all_cycles = cycles(options.vertices, edges)
        if len({i for c in all_cycles for i, _ in c}) < len(edges):
            continue
        generators = basis(options.vertices, edges, all_cycles)
        for k in options.moduli:
            m = len(edges)
            modular = flow_graph(k, m, generators, all_cycles, True)
            integral = flow_graph(k, m, generators, all_cycles, False)
            assert not integral[2] - modular[2]
            assert bool(integral[0]) == bool(modular[0])
            tested += 1
            nonempty += bool(modular[0])
            if modular[1] == 1 and integral[1] > 1:
                print('COUNTEREXAMPLE', k, edges, modular[:2], integral[:2], flush=True)
                return
            if modular[2] - integral[2]:
                incomplete_lifts += 1
                if incomplete_lifts == 1:
                    print('MODULAR MOVE WITH NO DIRECT LIFT', k, edges,
                          min(modular[2] - integral[2]), modular[:2], integral[:2], flush=True)
    print(f'Tested {tested} pairs, {nonempty} with flows, and {incomplete_lifts} with a modular move lacking a direct lift.')


if __name__ == '__main__':
    main()
