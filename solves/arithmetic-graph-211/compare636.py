from collections import Counter

def rows(path):
    with open(path,encoding='ascii') as f:
        for line in f:
            assert line.endswith('\n')
            yield tuple(map(int,line.split()))

def factors():
    values=[]
    counts=Counter()
    for q in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67):
        if q>=17:counts[211//q]+=1
        m=1
        for n in counts.values():
            for x in range(n):m*=x+1
        values.append(m)
    return values

def verify(parts):
    mult=factors()
    counts=Counter()
    hits=Counter()
    highest=Counter()
    solved={}
    for i in range(parts):
        first=list(rows('res636-'+str(i)+'.txt'))
        path='crt636-'+str(i)+'.txt'
        alt=list(rows(path))
        assert len(first)==len(alt)==46636
        for j,vals in enumerate(first):
            k,d,e,t,success,*steps=vals
            assert success==0 and len(steps)==len(mult) and steps[-1]==steps[-2]==0, vals
            assert all(a or not b for a,b in zip(steps,steps[1:])) and min(steps)>=0
            assert (k,d,e,t) not in solved
            solved[k,d,e,t]=j*parts+i
            counts[k]+=1
            highest[k,sum(y>0 for y in steps)]+=1
            if j<len(alt):
                assert alt[j][:4]==vals[:4] and list(alt[j][4:])==[a*b for a,b in zip(steps,mult)], (i,j,vals,alt[j])
                hits[k]+=1
    alljobs=list(rows('jobs636.txt'))
    assert len(alljobs)==len(set(alljobs))==186544
    assert len(alljobs)==len(solved)
    assert all(alljobs[t]==x for x,t in solved.items())
    print('first',sorted(counts.items()),'CRT matched',sorted(hits.items()))
    print('max nonzero layers by group',sorted((k,max(j for g,j in highest if g==k)) for k in counts))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    verify(4)
