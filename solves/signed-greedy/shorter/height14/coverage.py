"""Exhaustive complement of the analytic tests. No import from the cycle generator."""
from itertools import product,accumulate
from collections import Counter
from pathlib import Path
def why(v):
    t=abs(v[-1])
    if sum(c%t!=0 for c in v[:-1])<=1:return "pivot"
    if t==2:return "parity"
    prefix=list(accumulate(v[:-2]))
    if sum(-s for s in prefix if s<0)<t:return "forward"
    if v[-1]>0 and sum(s-1 for s in prefix if s>1)<t:return "backward"
    return "period"
def check(n,height,filename):
    histogram=Counter()
    unseen=set()
    for pre in product(range(-height,height+1),repeat=n-1):
        v=pre+(1-sum(pre),)
        if abs(v[-1])>height:continue
        if sum(v)!=1 or not v[0] or not v[-1]:continue
        result=why(v);histogram[result]+=1
        if result=="period":unseen.add(v)
    longest=0
    steps=0
    for j,line in enumerate(Path(filename).read_text().splitlines(),start=1):
        row=tuple(map(int,line.split()))
        assert len(row)==n+3 and row[0]==n, (filename,j)
        v=row[1:-2];start,period=row[-2:]
        assert v in unseen, ('duplicate or out of range',filename,j,v)
        unseen.remove(v)
        assert n-1<=start<=10**11 and 0<period<=10**11
        longest=max(longest,period);steps+=start+period
    assert not unseen, ('missing',len(unseen),sorted(unseen)[:4])
    print(n,height,sum(histogram.values()),dict(histogram),'terms',steps,'longest cited period',longest)
    return histogram,steps
if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions must be enabled")
    import sys
    total=Counter();k=0
    for m,H in [(3,51),(4,20),(5,14)]:
        file=f'periods-{m}-{H}.txt'
        table,s=check(m,H,file)
        if '--negative-test' in sys.argv:
            from tempfile import TemporaryDirectory
            with TemporaryDirectory(dir='.') as d:
                tmp=Path(d)/'modified'
                lines=Path(file).read_text().splitlines()
                for q in [lines[1:],lines+[lines[0]],[' '.join(lines[0].split()[:-1]+['0'])]+lines[1:]]:
                    tmp.write_text('\n'.join(q)+'\n')
                    try:check(m,H,tmp)
                    except AssertionError:continue
                    raise AssertionError('invalid table accepted')
            print('Rejected missing, duplicate and zero-period rows')
        k+=s;total+=table
    print("total",sum(total.values()),dict(total),"terms",k)
