"""Exact formulas and independent cyclic simple-path checks. Requires Python 3.9+."""
from functools import lru_cache
from itertools import product
from math import factorial, gcd, lcm, perm, prod

def short(n,L):
    return [q for q in range(2,L) if n%q==0]

@lru_cache(None)
def width(q):
    return 1 if q==2 else sum(gcd(a,q)==1 for a in range(1,q))//2

@lru_cache(None)
def limits(n,L):
    assert n>=1 and L>=4 and L%2==0
    small=short(n,L)
    maxima=[d for d in small if not any(e!=d and e%d==0 for e in small)]
    return n//2-sum(map(width,small)),tuple(maxima)

def minimum(n,L):
    if n%L==0:return None
    long,maxima=limits(n,L)
    return long+len(maxima)

def optimum(n,L):
    k=minimum(n,L)
    if k is None:return 0
    _,maxima=limits(n,L)
    return factorial(k)*prod(sum(e%q==0 for e in maxima)**width(q)
                            for q in short(n,L) if q not in maxima)

def count(n,L,k):
    t=minimum(n,L)
    if t is None or t>k:return 0
    long,_=limits(n,L)
    small=short(n,L)
    coeff={}
    for d in reversed([1]+small):
        coeff[d]=1-sum(b for e,b in coeff.items() if e%d==0)
    support=[q for q in coeff if coeff[q]]
    value=0
    for bounds in product(support,repeat=k-long):
        value+=prod(coeff[b] for b in bounds)*prod(
            sum(b%q==0 for b in bounds)**width(q) for q in small)
    return perm(k,long)*value

def upper(k,L):
    # Only the constant-width interval above 2k needs testing.
    bound=sum(width(q) for q in range(2,L))
    return max(n for n in range(2*k+1,2*k+2+2*bound) if n%L and minimum(n,L)<=k)

def direct(n,dist):
    neighbors=[sum(1<<((x+a)%n) for a in {s*d%n for d in dist for s in (-1,1)})
               for x in range(n)]
    # Find the component of zero directly.
    seen=front=1
    while front:
        t=front & -front
        front-=t
        y=neighbors[t.bit_length()-1]&~seen
        seen|=y
        front|=y
    def contains(L):
        @lru_cache(None)
        def walk(x,visited,need):
            if need==0:return bool(neighbors[x]&1)
            candidates=neighbors[x]&~visited
            if need==1:candidates&=neighbors[0]
            while candidates:
                b=candidates&-candidates
                candidates-=b
                if walk(b.bit_length()-1,visited|b,need-1):return True
            return False
        result=walk(0,1,L-1)
        walk.cache_clear()
        return result
    return {L for L in range(4,bin(seen).count('1')+1,2) if contains(L)}

def verify_all():
    families=colorings=columns=0
    for n in range(1,21):
        half=n//2
        cycles=[]
        for subset in range(1<<half):
            dist=[i+1 for i in range(half) if subset>>i&1]
            actual=direct(n,dist)
            size=n//gcd(n,*dist)
            if len(dist)==1:predicted={size} if size>=4 and size%2==0 else set()
            else:predicted=set(range(4,size+1,2))
            assert actual==predicted,(n,dist,actual,predicted)
            cycles.append(actual)
            families+=1
        # Count partitions into unlabeled, nonempty safe classes by anchoring the first bit.
        for L in range(4,23,2):
            @lru_cache(None)
            def ways(mask):
                if not mask:return (1,)+(0,)*half
                totals=[0]*(half+1)
                anchor=mask&-mask
                local=mask
                while local:
                    if local&anchor and L not in cycles[local]:
                        for i,v in enumerate(ways(mask^local)[:-1]):totals[i+1]+=v
                    local=(local-1)&mask
                return tuple(totals)
            row=ways((1<<half)-1)
            observed=next((a for a,b in enumerate(row) if b),None)
            assert minimum(n,L)==observed,(n,L,observed)
            assert optimum(n,L)==(0 if observed is None else row[observed]*factorial(observed))
            for k in range(7):
                expected=sum(v*perm(k,a) for a,v in enumerate(row))
                measured=count(n,L,k)
                assert measured==expected,(n,L,k,measured,expected)
                colorings+=1
            columns+=1
    print('cyclic graphs',families,'minimum/optimum pairs',columns,'named totals',colorings)
    for L in (4,6,8,10,12):
        period=lcm(*range(1,L+1))//2
        offsets=[upper(k,L)-2*k-1 for k in range(period)]
        assert all(upper(k+period,L)==upper(k,L)+2*period for k in range(period))
        assert all(upper(k,L)==max(n for n in range(1,2*k+2+L*L)
                              if n%L and minimum(n,L)<=k) for k in range(61))
        exact=next(t for t in range(1,period+1) if period%t==0 and
              all(offsets[i]==offsets[i%t] for i in range(period)))
        print('L',L,'period bound',period,'minimal offset period',exact,
              'min and max bonus',min(offsets),max(offsets),'first maximum k',offsets.index(max(offsets)))
        if L==6:print('six-cycle bonuses k=0..29',*offsets)
    print('L=6, k=8, N=20: minimum',minimum(20,6),'optimal assignments',optimum(20,6))
    print('L=8, N=30: minimum',minimum(30,8),'optimal assignments',optimum(30,8))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    verify_all()
