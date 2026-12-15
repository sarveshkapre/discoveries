"""Recompute integral exposure by bipartite matching and by enumerating gate cuts."""
from itertools import combinations, product
from random import Random


def exposure(budgets, caps, allowed):
    gates = [gate for gate, cap in enumerate(caps) for _ in range(cap)]
    eligible = [[i for i, gate in enumerate(gates) if mask & (1 << gate)]
                for mask, supply in zip(allowed, budgets) for _ in range(supply)]
    owners = {}

    def augment(unit, seen):
        for slot in eligible[unit]:
            if slot in seen:
                continue
            seen.add(slot)
            if slot not in owners or augment(owners[slot], seen):
                owners[slot] = unit
                return True
        return False

    matched = sum(augment(i, set()) for i in range(len(eligible)))
    cuts = range(1 << len(caps))
    optimum = min(sum(cap for i, cap in enumerate(caps) if cut & (1 << i))
                  + sum(b for b, mask in zip(budgets, allowed) if mask & ~cut)
                  for cut in cuts)
    assert matched == optimum
    return matched


def main():
    count = 0
    for m, n in ((2, 3), (3, 2)):
        for amounts in product(range(3), repeat=m+n):
            for allowed in product(range(1 << n), repeat=m):
                exposure(amounts[:m], amounts[m:], allowed)
                count += 1
    rng = Random(20261204)
    for _ in range(512):
        b, c = ([rng.randrange(4) for _ in range(3)] for _ in range(2))
        allowed = [sum(rng.randrange(2) << i for i in range(3)) for _ in b]
        exposure(b, c, allowed)
        count += 1
    assert count == 31616
    assert exposure((8, 2), (2, 4, 4), (1, 6)) == 4
    assert exposure((6, 2, 3), (1, 1, 4, 5, 5), (3, 6, 24)) == 7
    print(f"{count} matching optima equal the gate-cut minima. Two manuscript examples give 4 and 7.")

    graphs = identities = 0
    for n in range(1, 6):
        edges = [1 << u | 1 << v for u, v in combinations(range(n), 2)]
        for bits in range(1 << len(edges)):
            graph = [edge for i, edge in enumerate(edges) if bits & (1 << i)]
            graphs += 1
            for subset in range(1 << n):
                inside = [(edge & subset).bit_count() for edge in graph]
                crossing = sum(size == 1 for size in inside)
                for k in range(len(graph)+1):
                    weighted_difference = 2*sum(size > 0 for size in inside) - sum(inside) - k*bool(subset)
                    assert weighted_difference == (crossing-k if subset else 0)
                    identities += 1
    assert (graphs, identities) == (1099, 200878)
    print(f"{identities} weighted coverage identities on {graphs} labeled graphs through five vertices.")


if __name__ == "__main__":
    main()
