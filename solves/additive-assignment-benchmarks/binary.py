"""Check four-label binary routing using integer products and rational comparisons."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, log2, prod
from pathlib import Path
import csv
import json
import sys

folder = Path(__file__).resolve().parent
maps = list(permutations(range(4)))
full = (1 << len(maps)) - 1

def histogram(mask):
    selected = [p for i,p in enumerate(maps) if (mask >> i) & 1]
    counts = [sum(p[q] == j for p in selected) for q in range(4) for j in range(4)]
    folded = Counter(min(c,6-c) for c in counts)
    return (len(selected), *(folded[i] for i in range(4)))

def objective(key):
    # 2 raised to 96 times the mean base-two conditional entropy.
    size, *counts = key
    group_sizes = (size**size * (24-size)**(24-size))**4
    denominator = prod((c**c * (6-c)**(6-c))**count for c,count in enumerate(counts))
    return Fraction(group_sizes,denominator)

def canonical(mask):
    return min(mask,mask^full)

if not __debug__:raise SystemExit('Please enable assertions.')
output=sys.stdin.read()
histograms = {}
for line in output.splitlines():
    *key, ways, mask = map(int,line.split())
    key = tuple(key)
    assert key == histogram(mask) and sum(key[1:]) == 16 and key not in histograms
    histograms[key] = ways
assert sum(histograms.values()) == 2**23
with (folder/'frontier.csv').open() as stream:
    historic = {int(row['size']):row for row in csv.DictReader(stream) if row['n']=='4'}
by_size = {}
for m in range(13):
    group = [(objective(key),ways) for key,ways in histograms.items() if key[0]==m]
    assert sum(ways for _,ways in group) == comb(24,m)//(2 if m==12 else 1)
    best = min(value for value,_ in group)
    num = sum(ways for value,ways in group if value==best)
    assert (objective(histogram(int(historic[m]['mask']))),int(historic[m]['ways'])) == (best,num)
    by_size[m] = (best,num)
value = min(best for best,num in by_size.values())
assert {m for m,(best,num) in by_size.items() if best==value}=={12}
# Ask whether the target of a fixed query lies in a pair of labels, or ask the inverse question.
cuts = set()
for q in range(4):
    for pair in combinations(range(4),2):
        cuts.add(canonical(sum(1<<i for i,p in enumerate(maps) if p[q] in pair)))
        cuts.add(canonical(sum(1<<i for i,p in enumerate(maps) if p.index(q) in pair)))
assert len(cuts)==by_size[12][1]==24
assert all(objective(histogram(mask))==value for mask in cuts)
assert len(histograms)==599
parity=sum(1<<i for i,p in enumerate(maps)
           if sum(x>y for j,x in enumerate(p) for y in p[j+1:])%2)
assert objective(histogram(parity))==2**192
print(json.dumps(dict(histograms=len(histograms),total=sum(histograms.values()),
                      optimum=str(value),bits=log2(value)/96,parity_bits=2,
                      optimizers=sorted(cuts),sizes={m:[str(v),c] for m,(v,c) in by_size.items()})))
