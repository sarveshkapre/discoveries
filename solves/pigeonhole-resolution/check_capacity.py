"""Check critical-assignment capacities and the public positive control."""
from collections import Counter
from itertools import combinations, permutations
import json
from pathlib import Path

root = Path(__file__).resolve().parent


def capacities():
    # Fix (0,1) in hole 0, pivot on (1,0). Relabeling covers all 80 orientations.
    marker, pivot = 0, 4
    critical = [{marker, pivot} | {4 * p + h for p, h in zip(range(2, 5), seats)}
                for seats in permutations(range(1, 4))]
    # A falsified child's negative cells are a subset of the true cells.
    # The marker is retained and non-tautologicity excludes the pivot.
    covers = Counter()
    for seats in critical:
        optional = sorted(seats - {marker, pivot})
        for size in range(len(optional) + 1):
            for cells in combinations(optional, size):
                covers[frozenset((marker, *cells))] += 1
    maximum = [max((n for cells, n in covers.items() if len(cells) == d), default=0)
               for d in range(1, 6)]
    assert maximum == [6, 2, 1, 1, 0]
    print("Critical assignments per collision child, by negative-literal count 1,2,3,4,5+: 6,2,1,1,0.")


def profile():
    trace = json.loads((root / "solareyon-156.json").read_text())
    col = 0
    other = 0
    input_ids = set()
    for i, (clause, reason) in enumerate(trace):
        if reason is None:
            input_ids.add(i)
            continue
        _, negative, _ = reason
        n = trace[negative][0]
        is_collision = len(n) == 2 and all(x < 0 for x in n) and (n[0] - n[1]) % 4 == 0
        col += is_collision
        other += not is_collision
    assert (len(trace), len(input_ids), col, other) == (156, 45, 69, 42)
    print("Solareyon control: 45 axiom lines, 69 collision-parent resolutions, 42 other resolutions.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    capacities()
    profile()
