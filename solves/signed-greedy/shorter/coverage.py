"""Check that the three tables cover exactly the non-pivot rows."""
from itertools import product
from pathlib import Path
import subprocess

def audit(m,height):
    # Independent enumeration of all coordinates, including the final one.
    expected=set()
    pivot=0
    for c in product(range(-height,height+1),repeat=m):
        if c[0] and c[-1] and sum(c)==1:
            if sum(v%c[-1]!=0 for v in c[:-1])<=1:
                pivot+=1
            else:
                expected.add(c)
    seen=set()
    steps=0
    best=None
    p=Path(f'witness-{m}-{height}.txt')
    for line in p.read_text().splitlines():
        row=list(map(int,line.split()))
        assert row[0]==m and len(row)==m+3
        c=tuple(row[1:-2]); n,t=row[-2:]
        assert m-1<=n<=10**9 and 1<=t<=10**9 and c not in seen
        seen.add(c)
        steps+=n+t
        if best is None or best[0]<t:
            best=t,c,n
    assert seen==expected
    print('length',m,'height',height,'pivot',pivot,'periods',len(seen),
          'total',pivot+len(seen),'largest period witness',best,flush=True)
    with p.open('rb') as f:
        r=subprocess.run(['./replay'],stdin=f,stdout=subprocess.PIPE,check=True)
    result=r.stdout.decode().strip()
    assert result==f'verified {len(seen)} periods, {steps} total terms including seeds'
    print(result,flush=True)
    return steps

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    print('total terms',sum(audit(m,h) for m,h in [(3,18),(4,9),(5,6)]))
