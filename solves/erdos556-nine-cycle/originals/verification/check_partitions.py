"""Cross-check the two nine-cycle exclusions without replaying either SAT proof."""
import json
from itertools import combinations
from pathlib import Path

from check_erdos556 import check_assignments, check_cyclic, clauses, remove_cyclic_symmetry


inputs = Path(__file__).resolve().parents[1] / "recovered"
slots = 16
formula = clauses((inputs / "cyclic_K33_C9.cnf").read_text().splitlines())
witnesses = remove_cyclic_symmetry(check_assignments(formula, slots), slots)
support_count = check_cyclic(witnesses)

# A verified monochromatic cycle forbids its distance set in every color.
forbidden = bytearray(1 << slots)
for clause in witnesses:
    distances = {(-literal - 1) // 3 for literal in clause}
    forbidden[sum(1 << distance for distance in distances)] = 1
for distance in range(slots):
    bit = 1 << distance
    for mask in range(1 << slots):
        if mask & bit and forbidden[mask ^ bit]:
            forbidden[mask] = 1

allowed = [mask for mask, excluded in enumerate(forbidden) if not excluded]
full = (1 << slots) - 1
partitions = sum(
    1 for first in allowed for second in allowed
    if first & second == 0 and not forbidden[full ^ (first | second)]
)
assert partitions == 0
print(f"{support_count} verified supports, {len(allowed)} remaining masks, {partitions} ordered three-color partitions")

# These are precisely the edge colors in the four-block proof in the README.
archived = json.loads((inputs / "odd_n9_K32.json").read_text())
expected = [
    (u, v, 0 if u // 8 == v // 8 else 1 if u // 16 == v // 16 else 2)
    for u, v in combinations(range(32), 2)
]
assert sorted(tuple(edge) for edge in archived["edges"]) == expected
print(f"All {len(expected)} edges agree with the four-block coloring")
