"""Recount the cyclic families and check the archived witnesses and labelled counts."""
import hashlib
import json
import math
from itertools import combinations, product
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
data = json.loads((root / "july-data.json").read_text())


def has_cycle(neighbors, length, roots):
    def extend(first, last, visited, size):
        if size == length:
            return first in neighbors[last]
        return any(extend(first, v, visited | {v}, size + 1)
                   for v in neighbors[last] if v > first and v not in visited)

    return any(extend(v, v, {v}, 1) for v in roots)


def check_certificates():
    good = 0
    for name, cert in data["certificates"].items():
        payload = {k: v for k, v in cert.items() if k != "sha256_without_hash_field"}
        canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
        assert hashlib.sha256(canonical).hexdigest() == cert["sha256_without_hash_field"]
        n, k, length = cert["n_vertices"], cert["n_colors"], cert["target_cycle_length"]
        by_color = [[set() for _ in range(n)] for _ in range(k)]
        expected = set(combinations(range(n), 2))
        for u, v, c in cert["edges"]:
            assert (u, v) in expected and 0 <= c < k, (name, u, v, c)
            expected.remove((u, v))
            by_color[c][u].add(v)
            by_color[c][v].add(u)
        assert not expected, name
        found = any(has_cycle(g, length, range(n)) for g in by_color)
        assert found == name.startswith("negative_"), name
        good += int(not found)
    assert len(data["certificates"]) == 15 and good == 14
    print("14 valid complete colorings, including 10 instances of Dzido–Nowik–Szuca; one negative control rejected.")


def cyclic_count(n, k, length):
    # Translation sends a vertex of every possible monochromatic cycle to zero.
    width = n // 2
    bad = set()
    for mask in range(1 << width):
        allowed = [d for d in range(1, width + 1) if mask & 1 << (d - 1)]
        neighbors = [{(v + sign * d) % n for d in allowed for sign in (1, -1)}
                     for v in range(n)]
        if has_cycle(neighbors, length, [0]):
            bad.add(mask)
    count = 0
    for assignment in product(range(k), repeat=width):
        masks = [0] * k
        for index, color in enumerate(assignment):
            masks[color] |= 1 << index
        count += all(mask not in bad for mask in masks)
    return count


def c4_formula(n, k):
    width = n // 2
    return 0 if n % 4 == 0 or width > k else math.perm(k, width)


def main():
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("Use python3 check.py <output of count.cpp> with assertions enabled.")
    expected = {(r["n_vertices"], r["n_colors"], r["cycle_length"]):
                int(r["valid_labelled_colorings"]) for r in data["counts"]}
    actual = {}
    for line in Path(sys.argv[1]).read_text().splitlines():
        n, k, length, count = map(int, line.split())
        key = (n, k, length)
        assert key not in actual
        actual[key] = count
    assert actual == expected and len(actual) == len(data["counts"]) == 35
    print("All 35 labelled enumeration rows matched the independent graph-orbit counts.")
    for key in [(7, 3, 4), (8, 2, 6), (8, 2, 8)]:
        print(f"K{key[0]}, {key[1]} colors, forbid C{key[2]}: {actual[key]:,}")
    checked = 0
    for row in data["cyclic"]:
        n, k, length = row["n_vertices"], row["n_colors"], row["cycle_length"]
        observed = cyclic_count(n, k, length)
        assert observed == row["valid_labelled_color_assignments"]
        assert k * row["valid_after_color_fix"] == observed
        assert k * row["tested_after_color_fix"] == k ** (n // 2)
        if length == 4:
            assert c4_formula(n, k) == observed
        checked += k ** (n // 2)
    assert len(data["cyclic"]) == 8
    print(f"8 cyclic rows, {checked:,} labelled assignments. Only the K5 row admits a coloring.")
    for n in range(1, 13):
        for k in range(1, 5):
            assert cyclic_count(n, k, 4) == c4_formula(n, k)
    print("Direct cycle search agrees with the cyclic four-cycle formula on 48 small parameter pairs.")
    check_certificates()


if __name__ == "__main__":
    main()
