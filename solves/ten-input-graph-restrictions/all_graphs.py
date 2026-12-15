"""Check explicit witnesses, then classify every partial assignment of three graphs.

The cited 17-gate theorems and the Lean bounds listed in CREDITS.md are inputs.
This independent verifier uses no graph libraries or search-engine output other
than the tabulated bounds and the witness strings in derivations.json.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path
import json
import re

if not __debug__:
    raise SystemExit("Enable assertions for the verifier.")
here = Path(__file__).resolve().parent
V = range(10)


def records(name):
    return json.loads((here / name).read_text())


def declaration(text):
    return frozenset((int(a), int(b)) for a, b in re.findall(r'\(x (\d+) && x (\d+)\)', text))


def sources():
    tables = {g['id']: g for g in records('neighboring-graphs.json')['cases']}
    roots = {}
    for label, data in records('sources.json').items():
        n = int(label)
        text = data['statement']
        h = declaration(text)
        assert all(0 <= i < j < 10 for i, j in h)
        assert text.startswith('theorem PEqualNP.Outside.L_meta_' + label + ' :')
        assert text.endswith(' t → 17 ≤ t)' if n != 8401 else ' t → 15 ≤ t')
        if n != 8401:
            assert h == frozenset(map(tuple, tables[n]['edges']))
            assert data['git_blob'] == tables[n]['public_blob']
            assert data['author'] == tables[n]['public_author']
            assert data['contribution'].endswith('/' + str(tables[n]['public_pr']))
        else:
            assert text in (here / 'Archive8401.lean').read_text()
        roots[n] = h
    assert set(roots) == {136220, 136358, 136418, 8401}
    return roots


def vertices(g):
    return {i for e in g for i in e}


def decode(s):
    assert len(s) % 2 == 0
    edges = [(int(a), int(b)) for a, b in zip(s[::2], s[1::2])]
    assert edges == sorted(set(edges)) and all(i < j for i, j in edges)
    return frozenset(edges)


def apply(g, witness):
    """Read a ten-position injection, ignoring omitted vertices."""
    assert len(witness) == 10 and set(witness) <= set('-0123456789')
    mapping = {i: int(ch) for i, ch in enumerate(witness) if ch != '-'}
    assert len(mapping) == len(set(mapping.values()))
    assert set(mapping) == vertices(g)
    return frozenset(tuple(sorted((mapping[i], mapping[j])))
                     for i, j in g if i in mapping and j in mapping)


@cache
def weight(g):
    # The largest independent set gives a minimum cover by complementation.
    nodes = sorted(vertices(g))
    for k in range(len(nodes), -1, -1):
        for s in combinations(nodes, k):
            if all(pair not in g for pair in combinations(s, 2)):
                return len(g) + len(nodes) - k
    raise AssertionError


def remove(g, z):
    return frozenset((i, j) for i, j in g if not (z & ((1 << i) | (1 << j))))


def collapse(g, a, b):
    assert a != b and {a, b} <= vertices(g) and tuple(sorted((a, b))) not in g
    return frozenset(tuple(sorted(b if i == a else i for i in e)) for e in g)


def restrict(g, low, high):
    assert not low & high and 0 <= low < 1024 and 0 <= high < 1024
    singles = 0
    for i, j in g:
        if (high >> i) & (high >> j) & 1:
            return None
        if high & (1 << i):
            singles |= 1 << j
        if high & (1 << j):
            singles |= 1 << i
    singles &= ~low
    return singles, remove(g, low | high | singles)


def proof_table(roots, cert):
    known = {}
    bounds = {}
    for label, rows in records('bounds.json').items():
        n = int(label)
        assert len(rows) == {136220: 256, 136358: 190}[n]
        for item in rows:
            z = item['mask']
            assert (n, z) not in bounds
            s, h = restrict(roots[n], z % 1024, z // 1024)
            assert s == item['singletons']
            assert item['lower'] == item['upper'] == s.bit_count() + weight(h) - 1
            bounds[n, z] = item['lower']
    assert len(bounds) == 446
    pairs = re.findall(r'⟨\((\d+), (\d+)\), r(\d+)⟩', (here / 'AllCases.lean').read_text())
    assert len(pairs) == 190 and all(a == c and bounds[136358, int(a)] == int(b) for a, b, c in pairs)
    assert len(set(a for a, _, _ in pairs)) == 190
    for n, module in [(136220, 'FaceBridge'), (136358, 'Engine')]:
        assert declaration((here / (module + '.lean')).read_text()) == roots[n]
    # The last two unrestricted citations do not feed any proper face.
    assert list(cert['proofs'].values())[-2:][0][:2] == ['public', 136220]
    assert list(cert['proofs'].values())[-1][:2] == ['public', 136358]
    for key, rule in cert['proofs'].items():
        g = decode(key)
        assert g not in known and vertices(g) == set(range(len(vertices(g))))
        w = weight(g)
        reason, *data = rule
        if reason == 'support':
            assert not data and w == len(vertices(g))
        elif reason == 'public':
            n, m = data
            assert apply(roots[n], m) == g and w == (16 if n == 8401 else 18)
        elif reason == 'sample':
            n, z, m = data
            s, h = restrict(roots[n], z % 1024, z // 1024)
            assert apply(h, m) == g and bounds[n, z] == s.bit_count() + w - 1
        elif reason == 'special':
            z, m = data
            h = remove(roots[136418], 16)
            assert declaration((here / 'NineEngine.lean').read_text()) == h
            assert apply(remove(h, z), m) == g and {0: 15, 5: 11}[z] == w - 1
        elif reason == 'seven':
            m, = data
            code = (here / 'CoreTransfer.lean').read_text().split('def sideCore ')[1]
            h = declaration(code.split('def archiveCore ')[0])
            assert len(h) == 9 and apply(h, m) == g and w == 13
        elif reason == 'subset':
            parent, m = data
            h = decode(parent)
            assert h in known
            # The relabeling is from the selected edges of h to the target g.
            inv = {int(c): i for i, c in enumerate(m) if c != '-'}
            assert set(inv) == vertices(g)
            sub = frozenset(tuple(sorted((inv[a], inv[b]))) for a, b in g)
            assert apply(sub, m) == g and sub < h
            assert weight(h) == w + weight(h - sub)
        elif reason == 'quotient':
            key2, a, b, m = data
            h = apply(collapse(g, a, b), m)
            assert h == decode(key2) and h in known and weight(h) == w
        elif reason == 'leaf':
            key2, i, m = data
            h = apply(remove(g, 1 << i), m)
            assert h == decode(key2) and h in known and h and i in vertices(g)
            assert weight(h) + 1 == w
        elif reason == 'two':
            i, k0, m0, k1, m1 = data
            assert i in vertices(g)
            for t, a, b in [(0, k0, m0), (1, k1, m1)]:
                s, sub = restrict(g, (1-t) << i, t << i)
                h = apply(sub, b)
                assert h == decode(a) and h in known and h
                assert weight(h) + s.bit_count() + 2 >= w
        else:
            raise AssertionError(reason)
        known[g] = reason
    print('Proofs including one extra graph:', len(known), dict(sorted(Counter(known.values()).items())))
    return known


def isomorphic(g, h):
    def adj(edges, a):
        return {j for e in edges if a in e for j in e if a != j}
    def colors(edges):
        return {i: tuple(sorted(len(adj(edges, j)) for j in adj(edges, i)))
                for i in vertices(edges)}
    left, right = colors(g), colors(h)
    if Counter(left.values()) != Counter(right.values()):
        return False
    ordered = sorted(left, key=lambda a: -len(left[a]))

    def extend(p):
        if len(p) == len(left):
            return True
        a = ordered[len(p)]
        for b in right:
            if b in p.values() or right[b] != left[a]:
                continue
            if all((u in adj(g, a)) == (v in adj(h, b)) for u, v in p.items()):
                if extend({**p, a: b}):
                    return True
        return False

    return extend({})


def check():
    roots = sources()
    cover = records('derivations.json')
    known = proof_table(roots, cover)
    # Bit x of column j is coordinate j of the ten-bit input x.
    cols = [sum(1 << x for x in range(1024) if (x >> j) & 1) for j in V]
    full = (1 << 1024) - 1
    products = []
    unions = []
    for m in range(1024):
        u, p = 0, full
        for j in V:
            if m & (1 << j):
                u |= cols[j]
                p &= cols[j]
        products.append(p)
        unions.append(u)

    @cache
    def table(g):
        answer = 0
        for i, j in g:
            answer |= cols[i] & cols[j]
        return answer

    types = set()
    for n in (136220, 136358, 136418):
        g = roots[n]
        maps = cover['zero'][str(n)]
        assert len(maps) == 1024
        reduced = set()
        sizes = []
        for z, m in enumerate(maps):
            h = apply(remove(g, z), m)
            assert h in known
            if z:
                assert len(vertices(h)) < 10
            reduced.add(h)
            sizes.append(weight(h))
        types |= reduced
        values = Counter()
        constants = Counter()
        completions = 0
        for low in range(1024):
            high = low ^ 1023
            while True:
                mask = products[high] & ~unions[low]
                obj = restrict(g, low, high)
                if obj is None:
                    result, size = full, 0
                else:
                    s, h = obj
                    result = table(h) | unions[s]
                    size = max(0, s.bit_count() + sizes[low | high | s] - 1)
                assert result & mask == table(g) & mask
                assert mask.bit_count() == 1 << (10 - (low | high).bit_count())
                completions += mask.bit_count()
                values[size] += 1
                if result in (0, full):
                    constants[int(bool(result))] += 1
                if not high:
                    break
                high = (high - 1) & ~low
        assert completions == 4**10 and sum(values.values()) == 3**10
        print(n, len(reduced), 'types, counts by gate cost 0 through 17:', [values[i] for i in range(18)])
        print('Constants false / true:', constants[0], constants[1], 'single wires:', values[0] - sum(constants.values()))
    assert len(types) == 168 and len(known) == 169
    by_order = defaultdict(list)
    for g in types:
        by_order[len(vertices(g)), len(g)].append(g)
    for group in by_order.values():
        assert not any(isomorphic(g, h) for g, h in combinations(group, 2))
    print('Verified 168 pairwise nonisomorphic induced graphs, ignoring isolated vertices.')
    print('Verified 177147 restrictions and 3145728 completions, counting graph IDs separately.')


if __name__ == '__main__':
    check()
