"""Check the actual cuts of M(C_n) without the reduction used in the family proof."""
import json
from pathlib import Path


def graph(n):
    edges = set()
    for i in range(n):
        j = (i + 1) % n
        edges.update([tuple(sorted((i,j))), (i,n+j), (j,n+i), (n+i,2*n)])
    assert len(edges) == 4*n
    return sorted(edges)


def all_cuts(n, edges):
    # The apex is fixed. Gray order flips one old vertex or shadow at a time.
    neighbors = [0] * (2*n+1)
    for i,j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    side = 0
    cost = minimum = len(edges)
    multiplicity = 1
    for i in range(1, 1 << (2*n)):
        flip = i & -i
        adjacent = neighbors[flip.bit_length()-1]
        ones = (adjacent & side).bit_count()
        degree = adjacent.bit_count()
        opposite = degree-ones if side & flip else ones
        cost += 2*opposite-degree
        side ^= flip
        if cost < minimum:
            minimum = cost
            multiplicity = 1
        elif cost == minimum:
            multiplicity += 1
    assert cost == sum((side >> i & 1) == (side >> j & 1) for i,j in edges)
    return minimum, multiplicity


if __name__ == "__main__":
    archive = json.loads(Path(__file__).with_name("july-cases.json").read_bytes())
    cases = {row["cycle_length"]:row for row in archive["cases"]}
    assert sorted(cases) == [3,5,7,9,11]
    for n in range(3,12):
        edges = graph(n)
        if n in cases:
            row = cases[n]
            assert list(map(list,edges)) == row["edges"]
            mask = int(row["maxcut_side_mask"])
            assert sum((mask >> i & 1) != (mask >> j & 1) for i,j in edges) == row["maxcut"]
        beta, ways = all_cuts(n,edges)
        assert ways == (4 if n == 3 else (n if n % 2 else 2))
        assert beta == (n//2+2 if n%2 else n//2)
        if n in cases:
            assert beta == cases[n]["beta"] == len(edges)-cases[n]["maxcut"]
        print(f"Cycle {n}, vertices {2*n+1}, cuts {1 << (2*n)}, minimum monochromatic edges {beta}, minimizers {ways}")
