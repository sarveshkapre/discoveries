"""Compare the local restricted predicate and gate cases with the public ten-input task."""
from ast import literal_eval
from collections import Counter
import hashlib
from itertools import combinations
import json
from pathlib import Path
import re

p=Path(__file__).resolve().parent
def rhs(source,name):
    return re.search(r'^def '+name+r' : [^\n]*? := (.*)$',source,re.M).group(1)
def edges(text):
    return [(int(i),int(j)) for i,j in re.findall(r'\(x (\d+) && x (\d+)\)',text)]
if not __debug__:raise SystemExit('Run with assertions enabled.')
public=json.loads((p/'public-statement.json').read_text())['declaration']
target=(p/'statement.txt').read_text().strip()
assert public.split(' : ',1)[1]=='('+target+')'
pairs=edges(target)
assert len(set(pairs))==len(pairs)==13 and all(0<=i<j<10 for i,j in pairs)
engine=(p/'Engine.lean').read_text()
gates=(p/'GateProof.lean').read_text()
inputs=[int(x,16) for x in re.findall(r'0x[\da-fA-F]+',rhs(engine,'rawP'))]
n=int(rhs(engine,'NN'))
pairmask=int(rhs(engine,'AA'),0)
tg=int(rhs(engine,'TG'),0)
visible=tg|(pairmask<<n)
truth=[any((x>>i)&(x>>j)&1 for i,j in pairs) for x in range(1024)]
assert len(inputs)==10 and n==1887 and all(x.bit_length()<=2*n for x in inputs)
points=0
for bit in range(2*n):
    if (visible>>bit)&1:
        assignment=sum(((word>>bit)&1)<<j for j,word in enumerate(inputs))
        assert truth[assignment]==bool((tg>>bit)&1)
        points+=1
limits=literal_eval(rhs(gates,'graphQ'))
expected={16:15,32:15,64:15,1:14,2:14,4:14,8:14,128:13,256:13,1024:12,131072:12,16384:11}
assert len(limits)==12 and dict(limits)==expected
gs=re.findall(r'\((false|true),\s*(\d+),\s*(\d+)\)',rhs(gates,'graphGs'))
ops=Counter(x[0] for x in gs)
assert len(set(gs))==len(gs)==66 and all(0<=int(i)<int(j)<10 for _,i,j in gs)
assert ops == {'false': 42, 'true': 24}
neighbors = json.loads((p/'neighboring-graphs.json').read_text())
tables = {}
for case in neighbors['cases']:
    table = [any((word >> i) & (word >> j) & 1 for i, j in case['edges'])
             for word in range(1024)]
    bits = sum(1 << i for i, accepted in enumerate(table) if accepted)
    digest = hashlib.sha256(bits.to_bytes(128, 'little')).hexdigest()
    assert digest == case['truth_table_sha256_little_endian']
    assert sum(table) == case['positive_inputs']
    tables[case['id']] = table
assert set(tables) == {136220, 136358, 136418} and tables[136358] == truth
separators = neighbors['first_separating_input']
assert [tuple(row['tasks']) for row in separators] == list(combinations(sorted(tables), 2))
for row in separators:
    left, right = (tables[key] for key in row['tasks'])
    first = next(i for i in range(1024) if left[i] != right[i])
    assert first == row['input'] and [left[first], right[first]] == row['answers']
    assert [i for i in range(10) if first & (1 << i)] == row['vertices_set']
print('Identical local and public predicate: 13 edges, 1,024 assignments,',sum(truth),'positive.')
print('All',points,'active bit positions of the restricted encoding agree with the graph predicate.')
print('Twelve distinct restrictions, thresholds:',sorted(Counter(expected.values()).items()))
print('First-gate list:',ops['false'],'AND and',ops['true'],'OR cases.')
print('Three labeled graphs: all 1,024 evaluations per graph and three first separating inputs verified.')
