"""Check cyclic decimal cores exhaustively and track finite orbits by two separate cohorts."""
from collections import Counter
from random import Random

def cyclic_good(n,length):
    digits=f'{n:0{length}d}'
    return all(digits[i]!=digits[(i+1)%length] for i in range(length))

def cycles(k):
    modulus=10**k-1
    visited=set()
    good=[]
    for n in range(modulus):
        if n in visited:continue
        seq=[]
        where=n
        while where not in visited:
            seq.append(where);visited.add(where)
            where=2*where%modulus
        assert where==n
        if all(cyclic_good(x,k) for x in seq):
            good.append(tuple(seq))
    return good

def advance(n):
    word=str(2*n)
    while True:
        # Keep a digit only if both immediate neighbors differ from it.
        keep=''.join(ch for i,ch in enumerate(word)
                     if (i==0 or ch!=word[i-1]) and (i+1==len(word) or ch!=word[i+1]))
        if keep==word:return int(word)
        word=keep.lstrip('0') or '0'

def walk(n,limit):
    seen=set()
    while n not in (0,1,5):
        assert n not in seen and len(seen)<limit
        seen.add(n)
        n=advance(n)
    return len(seen),n

def evaluate(starts,limit):
    terminals=Counter();longest=(-1,None);count=0
    for label,n in starts:
        depth,target=walk(n,limit)
        terminals[target]+=1;count+=1
        if depth>longest[0]:longest=depth,label
    print(count,'starts; maximum first arrival',longest,'; terminal counts',sorted(terminals.items()))
    return count

def main():
    for k in range(2,6):
        safe=cycles(k)
        if k==2:
            assert set().union(*(set(c) for c in safe))=={r for r in range(99) if r%11}
        print('Width',k,'safe cycles by length',sorted(Counter(map(len,safe)).items()))
    cores=[r for r in range(1,99) if r%11]
    pure=(((r,t),int(f'{r:02}'*t)) for r in cores for t in (10,30,70,170))
    assert evaluate(pure,2500)==360
    rng=Random(323830)
    def perturbations():
        for trial in range(4000):
            r=rng.choice(cores)
            left,right=rng.randrange(10000),rng.randrange(10000)
            yield (trial,r,left,right),int(f'{left}'+f'{r:02}'*31+f'{right:04}')
    assert evaluate(perturbations(),1200)==4000
if __name__=='__main__':
    main()
