"""Check both July recursions, the lifting test and the surviving coverage receipts."""
import csv
import json
import math
import sys
from itertools import permutations
from pathlib import Path

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root))
import parity_bruhat as original


def cardinality(n):
    return math.factorial(n // 2) * math.factorial(n - n // 2)


def prefixes(w):
    return tuple(tuple(sorted(w[:k])) for k in range(1, len(w)))


def below(left, right):
    return all(a <= b for u, v in zip(left, right) for a, b in zip(u, v))


def insert(w, at, swap_pairs):
    head, tail = list(w[:at - 1]), list(w[at - 1:])
    if swap_pairs:
        assert len(tail) % 2 == 0
        tail[::2], tail[1::2] = tail[1::2], tail[::2]
    return tuple(head + [len(w) + 1] + tail)


def lifting_checks(m):
    words = list(permutations(range(1, m + 1)))
    orders = {w: prefixes(w) for w in words}
    ranks = {w: [[sum(a <= q for a in w[:i]) for q in range(m + 1)]
                 for i in range(m + 1)] for w in words}
    inserted = {(w, p): prefixes(insert(w, p, False)) for w in words for p in range(1, m + 2)}
    swapped = {(v, s): prefixes(insert(v, s, True)) for v in words for s in range(m + 1, 0, -2)}
    checked = failed_comparisons = 0
    for u in words:
        for v in words:
            if not below(orders[u], orders[v]):
                continue
            for s in range(m + 1, 0, -2):
                for p in range(s, m + 2):
                    windows = ((t, q) for t in range(p, m + 1) if (t - s) % 2
                               for q in range(v[t - 1], v[t - 2]))
                    first_failure = next(((t, q) for t, q in windows
                                          if ranks[u][t - 1][q] <= ranks[v][t - 1][q]), None)
                    direct = below(inserted[u, p], swapped[v, s])
                    assert direct == (first_failure is None)
                    if first_failure:
                        t, q = first_failure
                        ur, vr = inserted[u, p][t - 1], swapped[v, s][t - 1]
                        assert sum(a <= q for a in ur) < sum(a <= q for a in vr)
                        failed_comparisons += 1
                    checked += 1
    return checked, failed_comparisons


if not __debug__:
    raise SystemExit('Run with assertions enabled.')
for n in range(4, 12):
    images = set()
    for w in original.all_A(n):
        image = original.f_direct(w)
        assert original.f_parity_coordinates(w) == image
        assert original.in_B(image) and below(prefixes(w), prefixes(image))
        assert image not in images
        images.add(image)
    assert len(images) == cardinality(n)
    print(f'n={n}: {len(images):,} images, no duplicates and all Bruhat comparisons hold.', flush=True)
for m in range(1, 6):
    total, failures = lifting_checks(m)
    print(f'm={m}: {total:,} insertions compared; {failures:,} exact failure coordinates verified.')
with (root / 'exhaustive_table.csv').open() as stream:
    historical = list(csv.DictReader(stream))
assert [int(row['n']) for row in historical] == list(range(4, 19))
for row in historical:
    assert int(row['count']) == cardinality(int(row['n'])) and int(row['failures']) == 0
for n in (17, 18):
    for label in ('primary', 'independent'):
        r = json.loads((root / f'completed_n{n}_{label}.json').read_text())
        assert r['implementation'] == label and r['n'] == n and r['no_gaps_or_overlaps'] and r['complete']
        assert r['base_interval'] == [0, cardinality(n - 1)] and r['base_checked'] == r['expected_base'] == cardinality(n - 1)
        assert r['target_cases_certified'] == r['expected_target'] == cardinality(n)
    print(f'n={n}: both historical receipts report {cardinality(n):,} target cases. Large scans were not rerun.')
