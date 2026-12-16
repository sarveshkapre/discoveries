"""Rebuild all fibers and compare the exact Lean inputs without writing files.

Python 3.10+ with assertions enabled. Labels use product order, last axis fastest.
A fixed vector records archived costs, one entry per coordinate. We test joint
realizability of these numbers. We do not infer an underlying decision program.
"""
from collections import Counter, defaultdict, deque
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DIGEST = '102229062dad44a9d240dc5243c38782bac854a3c39f842376beef3336afe886'


def read_grids():
    raw = (ROOT / 'grids.json').read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    records = json.loads(raw)['grids']
    for g in records:
        assert set(g) == {'scenario', 'shape', 'labels', 'fixed'}
        assert isinstance(g['scenario'], int) and 0 <= g['scenario'] < 47
        assert g['shape'] and all(type(w) is int and w > 0 for w in g['shape'])
        assert prod(g['shape']) == len(g['labels']) and set(g['labels']) <= set('RFD')
        if g['fixed'] is not None:
            assert len(g['fixed']) == len(g['shape'])
            assert all(type(x) is int and 0 <= x <= len(g['labels']) for x in g['fixed'])
    return records


def lines(shape):
    coords = list(product(*(range(w) for w in shape)))
    for j, width in enumerate(shape):
        groups = defaultdict(list)
        for i, c in enumerate(coords):
            groups[c[:j] + c[j+1:]].append(i)
        for f in groups.values():
            assert len(f) == width
            yield j, f


def enumerate_grid(g):
    """Gray order. Only fibers containing the flipped bit can change cost."""
    labels, shape = g['labels'], g['shape']
    groups = list(lines(shape))
    free = [i for i, a in enumerate(labels) if a == 'D']
    value = [a == 'R' for a in labels]
    stats = [0] * len(shape)
    hit = [[] for _ in labels]
    count = []
    forced = [0] * len(shape)
    for k, (j, f) in enumerate(groups):
        count.append(sum(value[i] for i in f))
        stats[j] += len(f) * (0 < count[k] < len(f))
        forced[j] += len(f) * ({'R', 'F'} <= {labels[i] for i in f})
        for i in f:
            hit[i].append(k)
    least = sum(stats)
    opt = 1 + len(labels) * len(shape)
    ways = compatible = 0
    full = (1 << len(free)) - 1
    for step in range(full + 1):
        word = step ^ (step >> 1)
        if step:
            i = free[(step & -step).bit_length() - 1]
            value[i] = not value[i]
            for k in hit[i]:
                j, f = groups[k]
                w = len(f)
                before = 0 < count[k] < w
                count[k] += 1 if value[i] else -1
                after = 0 < count[k] < w
                stats[j] += w * (after - before)
        cost = sum(stats)
        if word == full:
            greatest = cost
        if cost < opt:
            opt = cost
            ways = 1
            witness = common = union = word
        elif cost == opt:
            ways += 1
            common &= word
            union |= word
        compatible += stats == g['fixed']
    fixed = g['fixed']
    assert fixed is None or compatible >= 1
    assert sum(forced) <= opt <= min(least, greatest)
    assert least + greatest <= len(labels) * len(shape) + sum(forced)
    improved = 0 if fixed is None else sum(a > b for a, b in zip(fixed, forced))
    return dict(floor=sum(forced), best=opt, gap=opt-sum(forced), least=least,
                greatest=greatest, choices=ways, variable=(union ^ common).bit_count(),
                compatible=compatible, witness=witness, count=full+1, improved=improved)


def route(fibers, start_id):
    """Residual augmentations give local integral lower-bound witnesses."""
    cap = {}
    adj = defaultdict(list)

    def arc(u, v, w):
        assert (u, v) not in cap
        cap[u, v], cap[v, u] = w, 0
        adj[u].append(v)
        adj[v].append(u)

    active = {}
    inf = 1 + sum(map(len, fibers))
    for k, f in enumerate(fibers):
        if 0 in f and 1 in f:
            continue
        a = start_id + 2*k
        b = a + 1
        active[k] = a, b
        arc(a, b, len(f))
        for i in sorted(set(f)):
            arc(i, a, inf)
            arc(b, i, inf)
    units = 0
    while True:
        pred = {0: None}
        todo = deque([0])
        while todo and 1 not in pred:
            x = todo.popleft()
            for y in adj[x]:
                if cap[x, y] and y not in pred:
                    pred[y] = x
                    todo.append(y)
        if 1 not in pred:
            break
        path, y = [], 1
        while y != 0:
            path.append((pred[y], y))
            y = pred[y]
        w = min(cap[e] for e in path)
        for u, v in path:
            cap[u, v] -= w
            cap[v, u] += w
        units += w
    starts, ends, triples = Counter(), Counter(), []
    for k, f in enumerate(fibers):
        left, right = [], []
        if k in active:
            a, b = active[k]
            for i in sorted(set(f)):
                left.extend([i] * cap[a, i])
                right.extend([i] * cap[i, b])
            assert len(left) == len(right) == cap[b, a] <= len(f)
            starts.update(left)
            ends.update(right)
        triples.append((f, left, right))
    starts[1] += units
    ends[0] += units
    assert starts == ends
    return units, triples


def packet(g, r):
    index = []
    fresh = 2
    for a in g['labels']:
        index.append({'R': 0, 'F': 1, 'D': fresh}[a])
        fresh += a == 'D'
    fs = [[index[i] for i in f] for _, f in lines(g['shape'])]
    units, triples = route(fs, fresh)
    assert units == r['gap']
    ones = [0] + [i for i in range(2, fresh) if (r['witness'] >> (i-2)) & 1]
    assert sum(len(f) for f in fs if len({i in ones for i in f}) == 2) == r['best']
    return triples, ones, r['floor'], units


def vec(xs):
    return '[' + ','.join(map(str, xs)) + ']'


def as_lean(z):
    triples, ones, floor, gap = z
    tokens = ['⟨' + ','.join(map(vec, (f, a, b))) + '⟩' if a else 'plain ' + vec(f)
              for f, a, b in triples]
    return '⟨[\n    ' + ',\n    '.join(tokens) + '],\n    ' + vec(ones) + f',{floor},{gap}⟩'


def sources(data, rows):
    """Share literal packets only. Repeated scopes keep their own optima."""
    memo, numbers = {}, []
    for g, r in zip(data, rows, strict=True):
        key = tuple(g['shape']), g['labels']
        z = as_lean(packet(g, r))
        ident, check = memo.setdefault(key, (len(memo), z))
        assert z == check
        numbers.append(ident)
    assert len(memo) == 61
    chunks = [[] for _ in range(3)]
    for ident, text in memo.values():
        chunks[ident % 3].append((ident, text))
    opts = 'set_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n'
    for name, chunk in zip('ABC', chunks):
        out = '-- Derived from CedarBench and AutoCedar. Converted to weighted fibers. See NOTICE.txt.\n'
        out += 'import GridCut\n\nnamespace GridCut\n' + opts
        for i, text in chunk:
            out += f'\ndef sample{i} : Packet :=\n  ' + text + '\n'
            out += f'\ntheorem pass{i} : verify sample{i} = true := by decide +kernel\n'
        out += f'\nend GridCut\n\n#print axioms GridCut.pass{chunk[-1][0]}\n'
        yield 'Grid' + name + '.lean', out
    out = 'import GridA\nimport GridB\nimport GridC\nimport GridTotal\n\nnamespace GridCut\n' + opts
    for name, keep in [('matched', True), ('complete', False)]:
        take = [i for i, g in enumerate(data) if not keep or g['fixed'] is not None]
        used = sorted({numbers[i] for i in take})
        proofs = ',\n    '.join(','.join('pass'+str(j) for j in used[i:i+8])
                                for i in range(0, len(used), 8))
        ids = ['sample' + str(numbers[i]) for i in take]
        payload = ',\n   '.join(','.join(ids[i:i+9]) for i in range(0, len(ids), 9))
        out += f'\ndef {name} : List Packet :=\n  [{payload}]\n'
        b, v = (sum(rows[i][key] for i in take) for key in ['floor', 'best'])
        out += f'\ntheorem {name}_exact : {name}.length = {len(ids)} ∧ Minimum {name} {b} {v} := by\n'
        out += '  refine ⟨by decide +kernel,checked_totals _ _ _ ?_ (by decide +kernel) (by decide +kernel)⟩\n'
        out += f'  simp only [{name},List.all_cons,List.all_nil,Bool.and_self,{proofs}]\n'
    out += '\nend GridCut\n\n#print axioms GridCut.matched_exact\n#print axioms GridCut.complete_exact\n'
    yield 'GridArchive.lean', out


def report(data, rows):
    for match in (False, True):
        take = [i for i, g in enumerate(data) if not match or g['fixed'] is not None]
        n = sum(len(data[i]['labels']) for i in take)
        pairs = sum(len(data[i]['labels']) * len(data[i]['shape']) for i in take)
        masks = sum(len(data[i]['shape']) for i in take)
        scenarios = len({data[i]['scenario'] for i in take})
        selected = [rows[i] for i in take]
        print('matched' if match else 'full', 'scenarios, scopes, cells, axes, pairs',
              scenarios, len(take), n, masks, pairs)
        for k in ('floor', 'best', 'gap', 'least', 'greatest', 'count', 'variable'):
            print(k, sum(r[k] for r in selected))
        print('positive gap', sum(r['gap'] > 0 for r in selected))
        print('ambiguous optimum', sum(r['choices'] > 1 for r in selected))
        if match:
            print('archived', sum(sum(data[i]['fixed']) for i in take))
            print('strictly higher', sum(sum(data[i]['fixed']) > rows[i]['best'] for i in take))
            print('higher by axis', sum(r['improved'] for r in selected))
            print('unique compatible', sum(r['compatible'] == 1 for r in selected))
            print('multiple compatible', sum(r['compatible'] > 1 for r in selected))
    print('unmatched indices', [i for i, g in enumerate(data) if g['fixed'] is None])
    print('positive gaps (index, floor, optimum)')
    for i, r in enumerate(rows):
        if r['gap']:
            print(i, r['floor'], r['best'])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    data = read_grids()
    rows = [enumerate_grid(g) for g in data]
    report(data, rows)
    for name, text in sources(data, rows):
        assert (ROOT / name).read_bytes() == text.encode('utf-8'), name
        print(name, sha256(text.encode('utf-8')).hexdigest())
