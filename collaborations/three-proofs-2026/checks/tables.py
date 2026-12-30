"""Regenerate values for five source entries using only local arithmetic.

Compare SHA-256 digests of the decimal index-value pairs in the referenced
OEIS tables (28 December 2026). Number from 1, separate the fields by one
ASCII space, terminate each pair with one LF, and omit blank lines and comments.
For A380383 use the listed sequence in order. No network access is needed.
Pass a directory of the four local OEIS b-files for a row-by-row comparison.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import re
import sys
from elections import row, short_search
from jumps import direct, value
from squares import threshold

EXPECTED = {
    "094589": (10000, "bc118ad065948c59adf5a703d7594793d77930ec3d085b71c27b7e4c74d2364e"),
    "226912": (819, "9826a7bcaa04d1a1c8b6913481af6f6091ddaaeb7e356cbcef1de198c0f64903"),
    "380377": (10000, "fb0bdb0bf45b8b48f70428ab0489f27c72dc1c3657afbf7b8d8e6567567e95d3"),
    "380378": (5050, "d569c96351b27b7cfd4afc5e20e3496c01fbb70dfdc2bf076cd75a299bc86d78"),
    "380383": (43, "da7526422be5e47c6f3a5d6c4f0f0447ddaf4753de03f72a9b50c4b0c9fc5308"),
}


def check(seq, values, source_dir):
    count, digest = EXPECTED[seq]
    assert len(values) == count
    data = "".join(f"{i} {v}\n" for i, v in enumerate(values, 1)).encode("ascii")
    assert sha256(data).hexdigest() == digest, seq
    if source_dir and seq != "380383":
        file = source_dir / f"b{seq}.txt"
        rows = [s.strip() for s in file.read_text().splitlines()]
        rows = [s for s in rows if s and not s.startswith("#")]
        assert len(rows) >= count
        for i, (line, v) in enumerate(zip(rows, values), 1):
            assert tuple(map(int, line.split())) == (i, v), (seq, i, v, line)
    print(f"A{seq}  {count:5d} terms agree.  SHA-256 {digest}", flush=True)


def tile_row(n):
    """Count size lists by an exhaustive search of ordinary lattice tilings.

    The next uncovered cell has minimum height and is leftmost at that
    height. Its tile starts there. It covers a run of columns at equal
    height. Recursing on every possible side therefore includes every
    tiling, and each recursive placement lies in the remaining region.
    Reflecting the skyline preserves all attainable lists. We only need to
    store nonunit sides because the area determines how many units remain.
    """
    def bags(area, bound):
        yield ()
        for s in range(2, bound + 1):
            if s*s > area:
                break
            for tail in bags(area - s*s, s):
                yield (s,) + tail

    ranks = {bag: i for i, bag in enumerate(bags(n*n, n))}
    numbers = [n*n - sum(s*s - 1 for s in b) for b in ranks]
    # Bit i means that the multiset of rank i occurs. Group all changes
    # of rank with the same offset so we can add a square to a whole set.
    lookup = {}
    for s in range(2, n + 1):
        shifts = defaultdict(int)
        for b, i in ranks.items():
            j = ranks.get(tuple(sorted(b + (s,), reverse=True)))
            if j is not None:
                shifts[j-i] |= 1 << i
        assert min(shifts) > 0
        lookup[s] = list(shifts.items())

    shared = {}

    @lru_cache(None)
    def visit(h):
        y = min(h)
        if y == n:
            return 1  # Bit zero represents the empty multiset.
        i = h.index(y)
        k = i + 1
        while k < n and h[k] == y:
            k += 1
        answers = 0
        for s in range(1, min(k-i, n-y) + 1):
            g = h[:i] + (y+s,)*s + h[i+s:]
            child = visit(min(g, g[::-1]))
            if s == 1:
                answers |= child
            else:
                for shift, mask in lookup[s]:
                    answers |= (child & mask) << shift
        return shared.setdefault(answers, answers)

    full = visit((0,)*n)
    assert full.bit_length() <= len(ranks)
    counts = Counter(num for i, num in enumerate(numbers) if (full >> i) & 1)
    print(f"Side {n:2d}  {visit.cache_info().misses:6d} distinct skylines  "
          f"{sum(counts.values()):4d} distinct lists")
    visit.cache_clear()
    return [counts[i] for i in range(1, n*n + 1)]


def main(folder=None):
    a = direct(10000)
    for n in range(1, 10001):
        assert value(n, 2) == a[n], n
    check("094589", a[1:], folder)
    fixed = []
    votes = []
    even = []
    for n in range(1, 10001):
        if n <= 342:
            costs = [row(n, k) for k in range(1, n+1)]
            if n <= 100:
                fixed.extend(costs)
            votes.append(min(costs))
            if votes[-1] in costs[1::2]:
                even.append(n)
        else:
            votes.append(short_search(n)[0])
    check("380377", votes, folder)
    check("380378", fixed, folder)
    check("380383", even, folder)
    proof = (Path(__file__).resolve().parents[1] / "proofs" / "EvenList.lean").read_text()
    listing = proof.split("def listed : List ℕ := [")[1].split("]")[0]
    assert even == list(map(int, re.findall(r"\d+", listing)))
    tiles = {n: tile_row(n) for n in range(1, 14)}
    check("226912", [v for t in tiles.values() for v in t], folder)
    for n in range(7, 14):
        # The final element of each row has deficit zero.
        d = threshold(n)
        assert tiles[n][-d:] == tiles[n-1][-d:]
        delta = tiles[n][-d-1] - tiles[n-1][-d-1]
        assert delta > 0 and (n < 12 or delta == 1)
        print(f"Side {n:2d}  first loss at deficit {d:2d}  jump {delta}")
    print(f"All {sum(c for c, _ in EXPECTED.values()):,} table entries agree.")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 checks/tables.py [DIRECTORY_OF_B_FILES]")
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else None)
