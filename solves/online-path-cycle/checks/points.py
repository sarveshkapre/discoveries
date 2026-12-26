"""Match the marked evaluations on page 14 to coefficient rows for every order."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import re
from c7 import next_share

def schedule(source):
    lines = [line for line in source.splitlines() if re.match(r"^\\S[567], ", line)]
    names = ["one path", "path and isolate", "edge and three-path", "bridge", "extension"]
    assert len(lines) == len(names)
    result = {}
    for line, name in zip(lines, names):
        label, *cells = line.split('\\\\')[0].split('&')
        assert label.strip().endswith(', ' + name) and len(cells) == 3
        result[name] = [tuple(map(int, re.findall(r"\d+", c))) for c in cells]
    return result

def role(order):
    # Reconstruct the graph directly from final positions.
    def adjacent(i,j):
        return (order[i]-order[j]) % 7 in (1,6)
    def degree(i,k):
        return sum(adjacent(i,j) for j in range(k))
    if all(degree(i,4)==1 for i in range(4)):
        if degree(4,5)==2:
            return 'bridge', (4,5,6)
        # G is the connector adjacent to E. G can arrive before F.
        assert degree(4,5)==1 and adjacent(4,5)!=adjacent(4,6)
        return 'extension', (4,6,5) if adjacent(4,5) else (4,5,6)
    deg = [degree(i,5) for i in range(5)]
    if sum(deg)==8:
        return 'one path', (4,5,6)
    assert sum(deg)==6
    return ('path and isolate' if 0 in deg else 'edge and three-path'), (4,5,6)

def check(table, orders):
    forms = {tuple(pow(x, k, 67) for k in range(4)):x for x in range(53,67)}
    counts = Counter()
    for order in orders:
        history, shares = (), ()
        for i, pos in enumerate(order):
            history += (sum(1<<j for j in range(i) if abs(order[j]-pos) in (1,6)),)
            shares += (next_share(history, shares),)
        name, indices = role(order)
        observed = [tuple(forms[r[:4]] for r in shares[i] if r[:4] in forms) for i in indices]
        assert observed == table[name], (name, order, observed, table[name])
        counts[name,indices] += 1
    return counts

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    source = (Path(__file__).resolve().parents[1]/'closing.tex').read_text()
    table = schedule(source)
    counts = check(table,permutations(range(7)))
    assert sum(counts.values())==5040 and len(counts)==6
    for (name, indices), n in sorted(counts.items()):
        print(name, 'EFG arrival numbers', *(i+1 for i in indices), n)
    changed = schedule(source.replace('53,54,55','53,54,56'))
    try:
        check(changed, [(0,1,2,3,4,5,6)])
    except AssertionError:
        print('Altered point rejected.')
    else:
        raise AssertionError('Altered point accepted')
