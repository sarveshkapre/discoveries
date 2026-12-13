"""Verify minimality from integers only, without trusting either C++ program.

Every leaf supplies a collision on the entire remaining domain, or proves
the domain empty. The proof producer is not given control over the domains.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seventh import terms

MASKS = range(32)
TRIPLES = [(i,j,i+j) for i in range(1,32) for j in range(i+1,32) if not i&j]


def boxes(weights, limit):
    """Exact disjoint products of digits for 0 <= value < limit."""
    if limit == 0:
        return
    if len(weights)==1:
        yield (0,), (limit-1,)
        return
    w = weights[-1]
    top, rem = divmod(limit-1,w)
    if top:
        for low, high in boxes(weights[:-1],w):
            yield (*low,0), (*high,top-1)
    for low, high in boxes(weights[:-1],rem+1):
        yield (*low,top), (*high,top)


def sums(row):
    result = [0]
    for d in row:
        result += [s+d for s in result]
    return result


def empty(low,high):
    return any(a>b for a,b in zip(low,high,strict=True))


def restrict(lo,hi,mask,lower,bound):
    low,high = lo.copy(),hi.copy()
    if lower:
        low[mask]=max(low[mask],bound)
    else:
        high[mask]=min(high[mask],bound)
    # Each operation is a consequence of S_i + S_j = S_k.
    for _ in range(5):
        if empty(low,high):
            break
        changed=False
        for i,j,k in TRIPLES:
            if low[k]<low[i]+low[j]:
                low[k]=low[i]+low[j]
                changed=True
            if high[k]>high[i]+high[j]:
                high[k]=high[i]+high[j]
                changed=True
            if low[i]<low[k]-high[j]:
                low[i]=low[k]-high[j]
                changed=True
            if high[i]>high[k]-low[j]:
                high[i]=high[k]-low[j]
                changed=True
            if low[j]<low[k]-high[i]:
                low[j]=low[k]-high[i]
                changed=True
            if high[j]>high[k]-low[i]:
                high[j]=high[k]-low[i]
                changed=True
        if not changed:
            break
    return low,high


def tree(lines, low, high, w, h, q):
    tag,*args = next(lines).split()
    values = list(map(int,args))
    if tag == b'X':
        assert not args and empty(low,high)
        return 1
    if tag == b'C':
        i,L,t = values
        assert 1<=i<32 and L in (0,1)
        yes = restrict(low,high,i,L,t)
        no = restrict(low,high,i,1-L,t+1-2*L)
        return 1+tree(lines,*yes,w,h,q)+tree(lines,*no,w,h,q)
    assert tag == b'W'
    s,*k = values
    assert 1<=s<=h and len(k)==5 and k[0]>=-1
    # Write z = (s*y_1,...,s*y_5,s*q) + b. Verify b.w = 0.
    b = [0]*6
    for i,v in zip(range(5,0,-1),k,strict=True):
        b[i]+=v
        rest=w[i]
        for j in range(i-1,-1,-1):
            digit,rest=divmod(rest,w[j])
            b[j]-=v*digit
    assert sum(x*y for x,y in zip(b,w,strict=True)) == 0
    top=s*q+b[5]
    assert top>=0
    offsets=sums(b[:5])
    for i in MASKS:
        assert s*high[i]+offsets[i]+top<=h and s*low[i]+offsets[i]>=s-h
    return 1


def chunk(args):
    start,stop,body=args
    stream=iter(body.splitlines())
    nodes=count=0
    for h in range(start,stop+1):
        *w,x = terms(h)
        assert w[0]==1 and x>w[-1]
        p,t=divmod(x,w[-1])
        # Every witness at q=p-1 descends to q=1, since k[0]>=-1.
        for q,limit in ((p-1,w[-1]),(p,t)):
            if q==0:
                continue
            for low,high in boxes(w[:-1],limit):
                nodes+=tree(stream,sums(low),sums(high),w,h,q)
                count+=1
        assert next(stream)==f'E {h}'.encode()
    assert next(stream,None) is None
    return count,nodes


def chunks(path):
    start=1
    buf=bytearray()
    with path.open('rb') as f:
        for line in f:
            buf+=line
            if line.startswith(b'E '):
                h=int(line[2:])
                if h%30==0 or h==1199:
                    assert start<=h<=1199
                    yield start,h,bytes(buf)
                    buf.clear()
                    start=h+1
    assert not buf and start==1200


if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit('Run python3 -I -B check_finite.py finite-certificate.tsv')
    totals=list(map(chunk,chunks(Path(sys.argv[1]))))
    print('Finite lower bounds checked for h=1..1199.',sum(t[0] for t in totals),
          'boxes and',sum(t[1] for t in totals),'tree nodes.')
