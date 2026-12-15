"""Build a shortest nonliftable modular cycle move for k and increment c.

Each of two sets of alternating cycle vertices has total divergence k in
the least-positive residue representative. Chords internal to the sets
and their complement make the divergence zero modulo k at every vertex.
"""

import argparse


def parts(k, bound):
    q, r = divmod(k, bound)
    return [bound] * q + ([r] if r else [])


def instance(k, c):
    upper = parts(k, c - 2)
    lower = parts(k, k - c - 2)
    labels = [k - c + 1, k - c + 1]
    cycle = [x for d in upper for x in (labels[0], labels[1] + d)]
    cycle += [x for d in lower for x in (1, 1 + d)]
    n = len(cycle)
    m = 2 * len(upper)
    groups = [list(range(1, m, 2)), list(range(m + 1, n, 2)), list(range(0, n, 2))]
    edges = [(i, (i + 1) % n, r) for i, r in enumerate(cycle)]
    for group in groups:
        for vertex in group[1:]:
            residue = (cycle[vertex] - cycle[vertex - 1]) % k
            if residue:
                edges.append((group[0], vertex, residue))
    return n, groups, edges


def divergence(n, edges):
    totals = [0] * n
    for source, target, value in edges:
        totals[source] += value
        totals[target] -= value
    return totals


def check(k, c):
    n, groups, edges = instance(k, c)
    updated = [(a, b, (r + (c if e < n else 0)) % k)
               for e, (a, b, r) in enumerate(edges)]
    assert len({tuple(sorted((a, b))) for a, b, _ in edges}) == len(edges)
    for flow in (edges, updated):
        assert all(1 <= r < k for _, _, r in flow)
        assert all(d % k == 0 for d in divergence(n, flow))
    for cut, increment in zip(map(set, groups), (c, c - k)):
        imbalance = 0
        for a, b, r in edges:
            if (a in cut) == (b in cut):
                continue
            candidates = [x for x in (r, r - k) if 1 <= abs(x + increment) < k]
            assert len(candidates) == 1
            imbalance += candidates[0] * (1 if a in cut else -1)
        assert imbalance == k
    return n, len(edges)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-modulus', type=int, default=70)
    options = parser.parse_args()
    checked = 0
    for k in range(6, options.max_modulus + 1):
        for c in range(3, k - 2):
            check(k, c)
            checked += 1
    print(f'Checked {checked} modulus/increment pairs.')
    for k, c in [(6, 3), (7, 3), (11, 5)]:
        length, edges = check(k, c)
        print(f'k={k}, c={c}, cycle length={length}, edges={edges}')


if __name__ == '__main__':
    main()
