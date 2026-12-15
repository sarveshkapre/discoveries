"""Finite checks for the Markström three-sheet and cyclic classifications."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json
from verify_roots import inspect, base_checked

ROOT = Path(__file__).resolve().parent


def load(name):
    return json.loads((ROOT / (name + ".json")).read_bytes())


def graph(n, edges):
    g = [set() for _ in range(n)]
    for a, b in edges:
        assert 0 <= a < n and 0 <= b < n and a != b and b not in g[a]
        g[a].add(b)
        g[b].add(a)
    return g


def automorphisms(g):
    # Choose an unassigned vertex touching as many assigned vertices as possible.
    # Only adjacency to already assigned vertices is prescribed.
    n = len(g)
    image = {}
    triangles = [sum(x in g[y] for x, y in combinations(row, 2)) for row in g]

    def extend():
        if len(image) == n:
            yield tuple(image[i] for i in range(n))
            return
        u = max(set(range(n)) - image.keys(), key=lambda v: (len(g[v] & image.keys()), -v))
        for w in range(n):
            if w in image.values() or triangles[u] != triangles[w]:
                continue
            if all((v in g[u]) == (z in g[w]) for v, z in image.items()):
                image[u] = w
                yield from extend()
                del image[u]
    yield from extend()


def projective(row, p):
    first = next(x for x in row if x % p)
    t = pow(first, -1, p)
    return tuple((t * x) % p for x in row)


def pullback(m, row, image, p):
    volt = dict(zip(map(tuple, m["chords"]), row, strict=True))

    def old(a, b):
        u, v = image[a], image[b]
        return volt.get((u, v), 0) - volt.get((v, u), 0)

    pot = {0: 0}
    for _ in range(24):
        for u, v in m["spanning_tree"]:
            if u in pot:
                pot[v] = pot[u] + old(u, v)
            elif v in pot:
                pot[u] = pot[v] - old(u, v)
    assert len(pot) == 24
    assert all(pot[b] == pot[a] + old(a,b) for a,b in m["spanning_tree"])
    return projective([pot[u] + old(u, v) - pot[v] for u,v in m["chords"]], p)


def lift(m, voltages, p):
    d = dict(zip(map(tuple,m['chords']), voltages, strict=True))
    return graph(24*p, [(p*a+i,p*b+(i+d.get((a,b),0))%p)
                       for a,b in m['edges'] for i in range(p)])


def profiles(g, k):
    # Closed walk counts of lengths 1 through k at a vertex of each fiber.
    counts = []
    # Deck translations identify the profiles in each fiber.
    for start in range(0, len(g), len(g)//24):
        tr = []
        row = [int(j == start) for j in range(len(g))]
        for r in range(k):
            row = [sum(row[u] for u in ns) for ns in g]
            tr.append(row[start])
        counts.append(tuple(tr))
    return tuple(sorted(counts))


def cycle_forms(m):
    chords = dict((tuple(e), i) for i, e in enumerate(m["chords"]))
    forms = []
    for c in m["witness_cycles"]:
        assert len(c) == len(set(c)) == 16
        f = [0] * len(chords)
        for x, y in zip(c, c[1:] + c[:1]):
            e = (min(x, y), max(x, y))
            assert list(e) in m["edges"]
            if e in chords:
                f[chords[e]] += 1 if x < y else -1
        assert any(f)
        forms.append(tuple(f))
    assert len(forms) == 228
    return forms


def projective_survivors(forms, order, p):
    # Normalize the first nonzero assigned entry to 1. When the last
    # coordinate in a form is reached, its single forbidden value is known.
    done = [[] for _ in order]
    assert sorted(order) == list(range(13))
    for f in forms:
        used = [(j, f[j]) for j in order if f[j]]
        i, a = used[-1]
        assert abs(a) == 1
        done[i].append([(k, -a * b) for k, b in used[:-1]])
    row = [0] * len(order)
    nodes = Counter()
    found = set()
    assignments = 0

    def visit(depth, fixed):
        nonlocal assignments
        if depth == len(order):
            assert fixed
            z = projective(row, p)
            assert z not in found
            found.add(z)
            assignments += 1
            return
        nodes[depth] += 1
        v = order[depth]
        legal = (1 << p) - 1 if fixed else 3
        for short in done[v]:
            bad = sum(row[k] * coefficient for k, coefficient in short) % p
            legal &= ~(1 << bad)
            if not legal:
                break
        for x in range(p if fixed else 2):
            new = fixed or x != 0
            if legal & (1 << x):
                row[v] = x
                visit(depth + 1, new)
            else:
                left = len(order) - depth - 1
                assignments += p ** left if new else (p ** left - 1) // (p-1)

    visit(0, False)
    assert assignments == (p ** 13 - 1) // (p-1)
    return found, assignments, sum(nodes.values())


def obstructions(m, length):
    """All projected simple cycles of the specified length, up to translation.
    A cyclically nonbacktracking closed walk is usable if its total voltage
    is zero and no two different visits to the same base vertex coincide.
    """
    g = graph(24, m["edges"])
    table = {tuple(e): j for j, e in enumerate(m["chords"])}
    row = [0] * 13
    path = []
    totals = []
    out = set()

    def canonical(vector):
        first = next((x for x in vector if x), 1)
        return tuple((k, x if first > 0 else -x) for k, x in enumerate(vector) if x)

    def record():
        tests = set()
        for a in range(length):
            for b in range(a):
                if path[a] == path[b]:
                    diff = canonical([x - y for x, y in zip(totals[a], totals[b])])
                    if not diff:
                        return
                    tests.add(diff)
        out.add((canonical(row), tuple(sorted(tests))))

    def extend(u):
        if len(path) == length:
            if u == path[0] and path[-1] != path[1]:
                record()
            return
        path.append(u)
        totals.append(tuple(row))
        for v in g[u]:
            if v < path[0] or (len(path) > 1 and path[-2] == v):
                continue
            k = table.get((min(u,v), max(u,v)))
            step = 1 if u < v else -1
            if k is not None:
                row[k] += step
            extend(v)
            if k is not None:
                row[k] -= step
        path.pop()
        totals.pop()
    for u in range(24):
        extend(u)
    return sorted(out, key=lambda x: (len(x[0]), len(x[1]), x))


def survives(row, p, forbidden):
    def zero(form):
        return not sum(row[i] * a for i, a in form) % p
    return not any(zero(total) and not any(zero(sub) for sub in repeated)
                   for total, repeated in forbidden)


def ternary_zero_set(form):
    # Bit i represents the assignment whose little-endian ternary digits encode i.
    masks = [1, 0, 0]
    size = 1
    for coeff in form:
        masks = [masks[r] | (masks[(r-coeff) % 3] << size)
                 | (masks[(r-2*coeff) % 3] << (2*size)) for r in range(3)]
        size *= 3
    return masks[0]


def visits_cycle(g, start, length):
    def extend(u, seen):
        if len(seen) == length:
            return start in g[u]
        return any(extend(v, seen | {v}) for v in g[u] - seen)
    return extend(start, {start})


def affine_lift(m, row, reflect):
    d = dict(zip(map(tuple, m["chords"]), row, strict=True))
    return graph(72, [(3*a+i, 3*b+((-i if reflect else i)+d.get((a,b),0))%3)
                      for a,b in m["edges"] for i in range(3)])


def three(m):
    chords = {tuple(e): j for j, e in enumerate(m["chords"])}
    parity = {0: 0}
    for _ in range(24):
        for a, b in m["spanning_tree"]:
            if a in parity:
                parity[b] = 1 ^ parity[a]
            elif b in parity:
                parity[a] = 1 ^ parity[b]
    length = sum((1 ^ parity[a] ^ parity[b]) << j for (a,b),j in chords.items())
    assert length != 0
    # For each 16-cycle, store its binary support and both ternary zero sets.
    # Each bitset contains all 3**13 assignments in little-endian digit order.
    rows = []
    for c, form in zip(m["witness_cycles"], cycle_forms(m), strict=True):
        twisted = [0] * 13
        for j, (a, b) in enumerate(zip(c, c[1:] + c[:1])):
            e = min(a,b), max(a,b)
            if e in chords:
                twisted[chords[e]] += (-1)**j
        support = sum(1 << j for j, x in enumerate(form) if x)
        assert (length & support).bit_count() % 2 == 0
        rows.append((set(c), support, ternary_zero_set(form), ternary_zero_set(twisted)))
    missed = defaultdict(list)
    totals = Counter()
    for v in [None, *range(24)]:
        basis = {}
        masks = [(1 << (3**13)) - 1] * 2
        for cycle, w, a, b in rows:
            if v is not None and v not in cycle:
                continue
            while w:
                at = w.bit_length() - 1
                if at not in basis:
                    basis[at] = w
                    break
                w ^= basis[at]
            masks[0] &= ~a
            masks[1] &= ~b
        assert len(basis) == 12
        if v is None:
            assert masks == [0,0]
            continue
        for reflect, mask in enumerate(masks):
            totals[reflect] += mask.bit_count()
            while mask:
                spot = mask & -mask
                mask -= spot
                i = spot.bit_length() - 1
                row = tuple((i // 3**j) % 3 for j in range(13))
                g = affine_lift(m, row, reflect)
                if not any(visits_cycle(g, 3*v + t, 16) for t in range(3)):
                    assert not reflect
                    missed[row].append(v)
    assert len(missed) == 8
    normalized = {projective(k, 3): v for k, v in missed.items()}
    assert len(normalized) == 4
    for k, v in missed.items():
        assert v == normalized[projective(k, 3)]
    assert sorted(map(len, normalized.values())) == [3,7,7,7]
    assert sorted(sum(normalized.values(), [])) == list(range(24))
    # Avoid reliance on the support reduction for the explicit examples.
    for row, vertices in normalized.items():
        g = lift(m, row, 3)
        assert [v for v in range(24) if not visits_cycle(g, 3*v, 16)] == vertices
    print("Three sheets. Residual fiber and parameter pairs by sign", dict(totals))
    for row in sorted(normalized):
        print(row, normalized[row])
    return normalized


def orbits(m, p, rows, group):
    left = set(rows)
    reps = []
    while left:
        row = min(left)
        related = {pullback(m, row, perm, p) for perm in group}
        assert row in related and related <= left
        left -= related
        reps.append(row)
    return reps


def confirm_five(m, candidates):
    # The retained cycle witnesses are checked one at a time on their own lifts.
    rows = {}
    for entry in load("five"):
        row = tuple(entry["chord_voltages"])
        assert row in candidates and row not in rows
        c = entry["cycle"]
        assert len(c) == len(set(c)) == entry["length"]
        adj = lift(m, row, 5)
        assert all(0 <= u < 120 and v in adj[u] for u,v in zip(c, c[1:]+c[:1]))
        rows[row] = len(c)
    assert set(rows) == candidates
    assert Counter(rows.values()) == {8:37,16:70,32:4}
    return rows


def sharpness(m, survivors):
    d = load("sharp")
    row = tuple(d["base_chord_voltages"])
    assert row in survivors
    g = lift(m, row, 5)
    done, seen = set(), {0}
    while seen - done:
        u = next(iter(seen - done))
        done.add(u)
        seen.update(g[u])
    assert len(done) == len(g) == 120 and all(len(r) == 3 for r in g)
    c = d["cycle32"]
    assert len(set(c)) == len(c) == 32
    assert all(0 <= u < 120 and v in g[u] for u,v in zip(c, c[1:]+c[:1]))
    # Extra absence test on the actual graph, fixing one start per fiber.
    for l in (4,8,16):
        assert not any(visits_cycle(g, 5*v, l) for v in range(24))
    print("Checked a connected 120-vertex example and its 32-cycle.")


def main():
    assert __debug__
    inspect()
    m, _, _ = base_checked()
    group = list(automorphisms(graph(24, m["edges"])))
    assert len(group) == 3
    exceptional = three(m)
    assert len(orbits(m, 3, exceptional, group)) == 2
    forms = cycle_forms(m)
    order = [1,11,6,9,10,7,8,3,2,12,0,4,5]
    patterns = {j: obstructions(m,j) for j in (4,8,16)}
    assert [len(a) for a in patterns.values()] == [0,18,2265]
    # The projected walks with no repeated vertices were already screened.
    base_forms = {tuple((i,x*(1 if next(a for a in f if a)>0 else -1))
                        for i,x in enumerate(f) if x) for f in forms}
    assert {t for t,u in patterns[16] if not u} == base_forms
    patterns[16] = [(t,u) for t,u in patterns[16] if u]
    for p in (5,7):
        found, total, nodes = projective_survivors(forms, order, p)
        left = set(found)
        table = []
        if p == 5:
            five = confirm_five(m, found)
        for l, ds in patterns.items():
            left = {r for r in left if survives(r, p, ds)}
            table.append(len(left))
            if p == 5:
                assert left == {r for r, k in five.items() if k > l}
        assert table == ([111,74,4] if p == 5 else [17143,4538,40])
        reps = orbits(m, p, left, group)
        # An isomorphism preserves the multiset of rooted closed walk counts.
        signatures = {profiles(lift(m, x, p), 21) for x in reps}
        assert len(signatures) == len(reps) == (2 if p == 5 else 14)
        print("Prime", p, "projective count", total, "prefix nodes", nodes,
              "survival", table, "isomorphism classes", len(reps))
        for x in reps:
            print(x)
            g = lift(m, x, p)
            assert all(not visits_cycle(g, p*v, l) for l in (4,8,16) for v in range(24))
        if p == 5:
            sharpness(m, left)


if __name__ == "__main__":
    main()
