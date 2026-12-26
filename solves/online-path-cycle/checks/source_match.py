"""Read the Lean literals back via their decision trees. Compare every output
row at every real prefix to the original Python algorithm, independently of the generator.
The Lean validity proof itself does not use this comparison."""
import re, sys, itertools
if not __debug__: raise SystemExit("Run without -O")
from pathlib import Path
sys.path.insert(0,'.')
import c7
raw=Path('../proof/Tables.lean').read_text()
assert 'def data : Data := fun a => tab (7*a.2+a.1)' in raw
branches={}
for line in raw.splitlines():
    if not line.startswith("def tab"):continue
    name=line.split()[1]
    ts=iter(re.findall(r"0x[0-9a-f]+|tab[0-9]+|[0-9]+|if",line.split(':=')[1]))
    def parse():
        t=next(ts)
        if t.startswith('0x'):return int(t,16)
        if t.startswith('tab'):return branches[t]
        assert t=='if'
        split=int(next(ts))
        return (split,parse(),parse())
    branches[name]=parse()
    assert next(ts,None)==None
def data(k):
    r=branches['tab']
    while not isinstance(r,int):
        t,a,b=r
        r=a if k<t else b
    return r
seen=set()
for order in itertools.permutations(range(7)):
    h=();X=();w=0
    for t,a in enumerate(order):
        m=sum(1<<j for j,b in enumerate(order[:t]) if abs(a-b) in (1,6))
        h+=m,
        w+=m<<(7*t)
        out=c7.next_share(h,X)
        X+=out,
        x=data(7*w+t)
        for r in out:
            for c in r:
                assert (x&0xffffffff)==c
                x>>=32
        assert not x
        seen.add(7*w+t)
assert len(seen)==913
print("Original Python vs literal Lean dealer: all 913 reachable nodes, 5040 orders, 13088880 entries agree.")
