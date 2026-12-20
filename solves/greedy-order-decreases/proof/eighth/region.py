"""Check every branch and leaf by integer arithmetic.

An affine bound is stored as (slope, value at the start) on the half-line
under consideration. Finite problems use slope zero. For each mask i, a
region stores lower bounds on S_i and on -S_i at slots i and N+i.
"""
from functools import lru_cache
from struct import unpack

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")

D=6
N=1<<D
ZERO=(0,0)
ONE=(0,1)

def add(p,q):
    return p[0]+q[0],p[1]+q[1]

def sub(p,q):
    return p[0]-q[0],p[1]-q[1]

def scale(a,p):
    return a*p[0],a*p[1]

def le(p,q):
    return p[0]<=q[0] and p[1]<=q[1]

def smaller(a,b):
    for x,y in zip(reversed(a),reversed(b),strict=True):
        if x!=y:
            return le(add(x,ONE),y)
    return False

def canonical(rows):
    for j,row in enumerate(rows):
        assert len(row)==j
        for i,digit in enumerate(row):
            assert le(ZERO,digit)
            if i:
                assert smaller(row[:i],rows[i])

def predecessor(row,rows):
    """Subtract one by borrowing at the first nonzero digit."""
    for j,x in enumerate(row):
        if x==ZERO:
            continue
        assert le(ONE,x)
        tail=predecessor(rows[j],rows) if j else ()
        return tail+(sub(x,ONE),)+row[j+1:]
    raise AssertionError("zero has no predecessor")

def boxes(cap,rows):
    """All canonical digits up to and including cap."""
    if len(cap)==1:
        yield (ZERO,),cap
        return
    p=cap[-1]
    if p!=ZERO:
        assert le(ONE,p)
        for a,b in boxes(predecessor(rows[len(cap)-1],rows),rows):
            yield a+(ZERO,),b+(sub(p,ONE),)
    for a,b in boxes(cap[:-1],rows):
        yield a+(p,),b+(p,)

def sums(v):
    result=[ZERO]
    for x in v:
        result.extend([add(t,x) for t in result])
    return result

def rulebook():
    # For each pair of disjoint masks, S_a+S_b=S_c and its five rearrangements.
    out={}
    for a in range(1,N):
        for b in range(a+1,N):
            if a&b:
                continue
            c=a|b
            for triple in ((a,b,c),(N+a,N+b,N+c),
                           (c,N+b,a),(N+c,b,N+a),(c,N+a,b),(N+c,a,N+b)):
                j=len(out)
                key=33+j%64+256*(33+j//64)
                assert key not in out
                out[key]=triple
    assert len(out)==1806
    return out

RULES=rulebook()

def restrict(values,mask,lower,bound,hints):
    # A bound may replace a stronger one. This only enlarges the child.
    r=values.copy()
    if lower:
        r[mask]=bound
    else:
        r[N+mask]=scale(-1,bound)
    assert hints[:1]==b"~" and hints[-1:]==b"\n" and len(hints)%2==0
    size=len(hints)//2-1
    for key in unpack(f"<{size}H",hints[1:-1]):
        a,b,c=RULES[key]
        r[c]=add(r[a],r[b])
    return r

def impossible(r):
    for a in range(1,N):
        lo,neg=r[a],r[N+a]
        if lo[0]+neg[0]>=0 and lo[1]+neg[1]>0:
            return True
    return False

def parity(r,a,b):
    assert 0<a<b<N
    masks=(a,b,a^b)
    assert all(r[i]==scale(-1,r[i+N]) for i in masks)
    assert sum(r[i][0] for i in masks)%2==0
    assert sum(r[i][1] for i in masks)%2==1

def requirements(rows,q,h,s,carries):
    """For z=s(y,q)+sum k_i(e_i-A_i), bound every subset sum of z."""
    assert 1<=s and le((0,s),h)
    assert len(carries)==D and carries[0]>=-1
    u=[ZERO]*D+[scale(s,q)]
    for i,k in zip(range(D,0,-1),carries,strict=True):
        u[i]=add(u[i],(0,k))
        for j,digit in enumerate(rows[i]):
            u[j]=sub(u[j],scale(k,digit))
    assert le(ZERO,u[-1])
    t=sums(u[:-1])
    return ([sub(sub((0,s),h),x) for x in t]+
            [add(sub(u[-1],h),x) for x in t])

def verify(stream,h,rows,start,which,affine):
    """Return counts of roots, cuts, witnesses, contradictions and parity leaves."""
    def pair(a,b):
        return a,a*start+b
    rows=tuple(tuple(pair(*p) for p in row) for row in rows)
    h=pair(*h)
    canonical(rows)
    assert len(rows)==D+2
    candidate=rows[-1]
    assert le(ONE,candidate[-1])
    assert le((0,2),candidate[-1]) or any(le(ONE,x) for x in candidate[:-1])
    stats=[0,0,0,0,0]

    @lru_cache(maxsize=4096)
    def need(q,s,k):
        return requirements(rows,q,h,s,k)

    def tree(q,r):
        tag,*args=next(stream).split()
        data=list(map(int,args))
        if tag==b"X":
            assert not data and impossible(r)
            stats[3]+=1
        elif tag==b"P":
            parity(r,*data)
            stats[4]+=1
        elif tag==b"W":
            s,*k=data
            for (a,b),(u,v) in zip(r,need(q,s,tuple(k)),strict=True):
                assert s*a>=u and s*b>=v
            stats[2]+=1
        else:
            assert tag==b"C"
            if affine:
                mask,lower,a,b=data
            else:
                mask,lower,b=data
                a=0
            assert 1<=mask<N and lower in (0,1)
            left=restrict(r,mask,lower,pair(a,b),next(stream))
            right=restrict(r,mask,1-lower,pair(a,b+1-2*lower),next(stream))
            stats[1]+=1
            tree(q,left)
            tree(q,right)

    for full in (1,0):
        q=sub(candidate[-1],(0,full))
        limit=rows[-2] if full else candidate[:-1]
        if q==ZERO or not any(p!=ZERO for p in limit):
            assert not affine
            continue
        assert le(ONE,q)
        for i,(a,b) in enumerate(boxes(predecessor(limit,rows),rows)):
            if affine:
                tag,*args=next(stream).split()
                assert tag==b"B"
                expected=[which,full,i]
                for m,v in (q,*a,*b):
                    expected.extend([m,v-m*start])
                assert list(map(int,args))==expected
            stats[0]+=1
            tree(q,sums(a)+sums([scale(-1,t) for t in b]))
    if not affine:
        assert next(stream).split()==[b"E",str(which).encode()]
    assert not stream.read()
    assert stats[0]+stats[1]==sum(stats[2:])
    need.cache_clear()
    return stats
