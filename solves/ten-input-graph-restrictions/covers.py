"""Match lower bounds on samples with explicit AND/OR formulas on the full faces."""
import json
import re
from ast import literal_eval
from collections import Counter
from functools import cache
from pathlib import Path

root = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Checks require Python assertions.")


def rhs(source, name):
    return re.search(r'^def ' + name + ' : .*? := (.*)$', source, re.M)[1]


def read_tables(number):
    src = (root / ('Engine.lean' if number == 136358 else 'GraphEngine.lean')).read_text()
    width = int(rhs(src, 'NN'))
    assert width in (1887, 1920)
    if number == 136358:
        columns = [int(x, 16) for x in re.findall(r'0x[\da-f]+', rhs(src, 'rawP'))]
        active, target = int(rhs(src, 'AA'), 16), int(rhs(src, 'TG'), 16)
        rows = []
        for name in ('Faces16a64', 'LastFace'):
            body = (root / (name + '.lean')).read_text()
            hits = re.findall(r'^lemma r(\d+) : Imp \[\] (\d+) (\d+) :=', body, re.M)
            assert all(a == b for a, b, _ in hits)
            rows.extend((int(a), int(t)) for a, b, t in hits)
        assert len(rows) == 190
        assert set(literal_eval(rhs((root / 'GateProof.lean').read_text(), 'graphQ'))) <= set(rows)
    else:
        nums = [int(rhs(src, 'bigNat_' + str(i)), 16) for i in range(14)]
        columns, active, target = nums[3:13], nums[0], nums[13]
        rows = sum((literal_eval(rhs(src, 'rt' + str(j))) for j in range(1, 5)), [])
    assert len(columns) == 10 and len(rows) == len(dict(rows))
    assert active & ((1 << 64) - 1) == 0
    return width, columns, active, target, rows


def vertices(mask):
    return [i for i in range(10) if (mask >> i) & 1]


def face_mask(z, n, columns, active):
    full = (1 << n) - 1
    singles = (1 << 64) - 1
    keep = full
    for i, w in enumerate(columns):
        if (z >> i) & 1:
            keep &= ~(w | (w >> n))
        if (z >> (10 + i)) & 1:
            keep &= w & ((w >> n) | singles)
    return keep & (active | singles) | ((keep & active) << n)


def edges_of(b):
    left, right = b
    return frozenset(tuple(sorted((i, j))) for i in vertices(left) for j in vertices(right))


def cover(graph):
    """A minimum sum of shore sizes. Each shore is evaluated independently."""
    nbr = [0] * 10
    for i, j in graph:
        nbr[i] |= 1 << j
        nbr[j] |= 1 << i
    choices = {e: [] for e in graph}
    for left in range(1, 1 << 10):
        common = 1023
        for i in vertices(left):
            common &= nbr[i]
        right = common
        while right:
            if left < right:
                b = (left, right)
                covered = edges_of(b)
                assert covered <= graph and not left & right
                for e in covered:
                    choices[e].append((left.bit_count() + right.bit_count(), b, covered))
            right = (right - 1) & common

    @cache
    def solve(rest):
        if not rest:
            return 0, ()
        e = min(rest, key=lambda e: (len(choices[e]), e))
        options = []
        for weight, b, hits in choices[e]:
            if hits <= graph:
                cost, pieces = solve(rest - hits)
                options.append((weight + cost, (b,) + pieces))
        return min(options)
    return solve(graph)


def restriction(graph, z):
    low = z & 1023
    high = z >> 10
    assert not low & high and high.bit_count() <= 1
    singles = 0
    live = []
    for i, j in graph:
        e = (1 << i) | (1 << j)
        if low & e:
            continue
        if high & e:
            singles |= e ^ high
        else:
            live.append((i, j))
    remain = frozenset((i, j) for i, j in live if not singles & ((1 << i) | (1 << j)))
    return singles, remain


def matches(x, z):
    return (x & (z & 1023)) == 0 and (x & (z >> 10)) == (z >> 10)


def verify(number, graph):
    n, cols, active, target, rows = read_tables(number)
    status = Counter()
    answer = []
    table = [int(any((x >> i) & (x >> j) & 1 for i, j in graph)) for x in range(1024)]
    assert target == active | ((1 << 64) - 1)
    samples = {}
    for pos in range(2*n):
        if ((target | (active << n)) >> pos) & 1:
            x = sum(((w >> pos) & 1) << i for i, w in enumerate(cols))
            assert table[x] == ((target >> pos) & 1)
            samples[pos] = x
    for z, lower in sorted(rows):
        mask = face_mask(z, n, cols, active)
        sub = [x for i, x in samples.items() if (mask >> i) & 1]
        assert mask.bit_count() == len(sub) and all(matches(x, z) for x in sub)
        s, remaining = restriction(graph, z)
        weight, pieces = cover(remaining)
        assert frozenset().union(*(edges_of(b) for b in pieces)) == remaining
        upper = weight + s.bit_count() - 1
        assert lower <= upper
        checked = 0
        for x in range(1024):
            if matches(x, z):
                value = bool(x & s) or any(x & a and x & b for a, b in pieces)
                assert value == table[x]
                checked += 1
        assert checked == 2**(10 - z.bit_count())
        status[z.bit_count(), upper - lower] += 1
        answer.append(dict(mask=z, lower=lower, upper=upper, bits=len(sub),
                           distinct=len(set(sub)), inputs=checked, singletons=s,
                           bicliques=[list(b) for b in pieces]))
    print(number, 'packed bits and unique inputs', len(samples), len(set(samples.values())))
    print('Counts by (fixed inputs, gap)', sorted(status.items()))
    print('Exact matches', sum(r['lower'] == r['upper'] for r in answer), 'of', len(rows))
    print('Total truth-table rows checked', sum(r['inputs'] for r in answer))
    return answer


def main():
    graphs = json.loads((root / 'neighboring-graphs.json').read_text())['cases']
    return {str(g['id']): verify(g['id'], frozenset(map(tuple, g['edges'])))
            for g in graphs if g['id'] in (136358, 136220)}


if __name__ == '__main__':
    assert json.loads((root / 'bounds.json').read_text()) == main()
