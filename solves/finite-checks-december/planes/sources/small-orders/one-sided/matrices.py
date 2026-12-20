"""Verify the matrix identifications and explicit rectangle covers in the proof."""
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "order-five"))
from pair_budget import bits, host

REPRESENTATIVES = (64, 129, 131, 265, 267, 283, 299, 301)


def isomorphisms(source, target):
    """Use the same type permutation on both shores. Each returned map is checked."""
    n = len(source)
    if n != len(target):
        return
    assignment = [None] * n
    same_degree = [[j for j in range(n) if r.bit_count() == target[j].bit_count()
                    and ((r >> i) & 1) == ((target[j] >> j) & 1)] for i, r in enumerate(source)]

    def extend(unused):
        if not unused:
            assert sorted(assignment) == list(range(n))
            assert all(((source[i] >> j) & 1) == ((target[assignment[i]] >> assignment[j]) & 1)
                       for i in range(n) for j in range(n))
            yield tuple(assignment)
            return
        choices = []
        for i, mapped in enumerate(assignment):
            if mapped is None:
                choices.append(([j for j in same_degree[i] if j in unused and all(
                    ((source[i] >> k) & 1) == ((target[j] >> v) & 1)
                    for k, v in enumerate(assignment) if v is not None)], i))
        options, i = min(choices, key=lambda choice: len(choice[0]))
        for j in options:
            assignment[i] = j
            yield from extend(unused - {j})
            assignment[i] = None

    yield from extend(set(range(n)))


def exceptional_cells(wiring):
    h = host(wiring)
    perms = list(isomorphisms(h, h))
    # The host is symmetric. Transposition exchanges the two distinguished endpoints.
    assert all(((row >> j) & 1) == ((h[j] >> i) & 1) for i, row in enumerate(h)
               for j in range(len(h)))
    orbits = {}
    for i, row in enumerate(h):
        for j in bits(row):
            key = min(tuple(sorted((p[i], p[j]))) for p in perms)
            orbits[key] = orbits.get(key, 0) + 1
    return orbits


def cover(h, limit):
    n = len(h)
    columns = {(1 << n) - 1}
    for row in h:
        columns.update([m & row for m in columns])
    rectangles = []
    for c in sorted(columns - {0}):
        packed = sum(c << (i*n) for i, row in enumerate(h) if row & c == c)
        if packed:
            rectangles.append(packed)
    full = sum(r << (i*n) for i, r in enumerate(h))
    covering = {i: [q for q, rect in enumerate(rectangles) if rect >> i & 1] for i in bits(full)}

    @lru_cache(None)
    def solve(left, slots):
        if not left:
            return ()
        if not slots:
            return None
        pivot = min(bits(left), key=lambda i: len(covering[i]))
        for q in sorted(covering[pivot], key=lambda j: -(rectangles[j] & left).bit_count()):
            suffix = solve(left & ~rectangles[q], slots - 1)
            if suffix is not None:
                return (rectangles[q],) + suffix
        return None

    result = solve(full, limit)
    if result is None:
        raise ValueError("missing rectangle cover")
    union = 0
    for rectangle in result:
        rows = [(rectangle >> (n*i)) & ((1 << n)-1) for i in range(n)]
        assert len(set(rows) - {0}) == 1
        assert not rectangle & ~full
        union |= rectangle
    assert union == full
    return len(result)


def classify():
    ordered = {}
    for w in range(64, 512):
        ordered.setdefault(tuple(host(w)), []).append(w)
    counts = dict.fromkeys(REPRESENTATIVES, 0)
    for matrix, wires in ordered.items():
        rep = next(w for w in REPRESENTATIVES
                   if next(isomorphisms(matrix, host(w)), None) is not None)
        counts[rep] += len(wires)
    assert len(ordered) == 15 and sum(counts.values()) == 448
    rectangles = {w: cover(host(w), limit) for w, limit in
                  [(64, 2), (129, 6), (131, 4), (283, 8), (299, 6), (301, 8)]}
    return counts, rectangles


def two_error_patterns(wiring):
    """Unordered pairs of true host cells, retaining equality of physical endpoints."""
    from collections import Counter
    from itertools import combinations_with_replacement, product
    h = host(wiring)
    permutations = list(isomorphisms(h, h))
    edges = [(i,j) for i,row in enumerate(h) for j in bits(row)]
    orbits = Counter()
    for (a,b),(c,d) in combinations_with_replacement(edges, 2):
        for same_row, same_col in product(range(1+(a==c)), range(1+(b==d))):
            if same_row and same_col:
                continue  # These would be the same physical cell.
            images = []
            for p in permutations:
                e, f = sorted(((p[a],p[b]), (p[c],p[d])))
                images.append((*e,*f,same_row,same_col))
                e, f = sorted(((p[b],p[a]), (p[d],p[c])))
                images.append((*e,*f,same_col,same_row))
            orbits[min(images)] += 1
    # Distinct physical rows and columns permit every unordered raw-edge pair.
    # For one shared endpoint there is one additional case per pair of its neighbors,
    # including equal raw types on the other shore.
    base = len(edges)*(len(edges)+1)//2
    shared = sum(row.bit_count()*(row.bit_count()+1)//2 for row in h)
    assert sum(orbits.values()) == base + 2*shared
    return orbits


def corrected_matrix(wiring, mark):
    h = host(wiring)
    n = len(h)
    if not mark:
        return list(h), n
    i,j = mark[:2]
    point_types, line_types, holes = [i], [j], {(0,0)}
    if len(mark) == 6:
        r,s,same_point,same_line = mark[2:]
        if not same_point:
            point_types.append(r)
        if not same_line:
            line_types.append(s)
        holes.add((len(point_types)-1, len(line_types)-1))
        assert len(holes) == 2
    points = list(range(n)) + point_types
    lines = list(range(n)) + line_types
    rows = [sum(1 << y for y,l in enumerate(lines)
                if h[p] >> l & 1 and (x-n,y-n) not in holes) for x,p in enumerate(points)]
    return rows, len(lines)
