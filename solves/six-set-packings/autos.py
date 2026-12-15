"""Export point permutations preserving the published 99-block packing."""
from pathlib import Path
import sys
from seed_symmetry import load, maps

words = load(Path(sys.argv[1]))
group = sorted(set(maps(58, words, words)))
assert len(group) == 72
for p in group:
    print(*p)
