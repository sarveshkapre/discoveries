"""Check the affine trees on h=300*n+r, n>=4. No C++ assumptions."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formula import affine_rows

CUTOFF = 4
ZERO = (0, 0)
ONE = (0, 1)


def setup(k):
    global DIM, MASKS, DISJOINT
    assert 4 <= k <= 7
    DIM = k-2
    MASKS = 1 << DIM
    DISJOINT = [(a,b,a|b) for a in range(1,MASKS) for b in range(a+1,MASKS) if not a&b]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def scale(k, x):
    return k*x[0], k*x[1]


def le(a,b,start=None):
    cutoff = CUTOFF if start is None else start
    return a[0] <= b[0] and a[0]*cutoff+a[1] <= b[0]*cutoff+b[1]


def strictly(a,b,start=None):
    return le(add(a,ONE),b,start)


def lex_below(a,b):
    for x,y in zip(reversed(a),reversed(b),strict=True):
        if x != y:
            return strictly(x,y)
    return False


def check_canonical(digits, rows):
    for i, digit in enumerate(digits):
        assert le(ZERO,digit)
        if i:
            assert lex_below(digits[:i],rows[i])


def minus_one(digits, rows):
    for i,x in enumerate(digits):
        if x == ZERO:
            continue
        assert le(ONE,x)
        suffix = list(rows[i])
        if suffix:
            assert le(ONE,suffix[0])
            suffix[0] = sub(suffix[0],ONE)
        return tuple(suffix+[sub(x,ONE)]+list(digits[i+1:]))
    raise AssertionError("empty lower interval")


def expected_boxes(cap, rows):
    if len(cap) == 1:
        yield (ZERO,), cap
        return
    top = cap[-1]
    if top != ZERO:
        assert le(ONE,top)
        inner = minus_one(rows[len(cap)-1],rows)
        for low,hi in expected_boxes(inner,rows):
            yield (*low,ZERO), (*hi,sub(top,ONE))
    for low,hi in expected_boxes(cap[:-1],rows):
        yield (*low,top), (*hi,top)


def subset_sums(digits):
    result = [ZERO]*MASKS
    for mask in range(1,MASKS):
        low_bit = mask & -mask
        result[mask] = add(result[mask^low_bit],digits[low_bit.bit_length()-1])
    return result


def inconsistent(low,high,start=None):
    return any(strictly(h,l,start) for l,h in zip(low[1:],high[1:],strict=True))


def update(low, high, subset, lower, value, steps=None, start=None):
    low, high = low.copy(), high.copy()
    if lower:
        assert le(low[subset],value,start)
        low[subset] = value
    else:
        assert le(value,high[subset],start)
        high[subset] = value
    # start=200 is a heuristic for choosing between two valid bounds.
    # Every deduction here is valid from n=4, even if it weakens a bound.
    # Leaf checks use CUTOFF=4, never the heuristic.
    for _ in range(DIM):
        if inconsistent(low,high,start):
            break
        changed = False
        for index,(a,b,c) in enumerate(DISJOINT):
            for array,slot,expr,raising,rule in (
                (low,c,add(low[a],low[b]),True,0),
                (high,c,add(high[a],high[b]),False,1),
            ):
                old = array[slot]
                if old!=expr and (le(old,expr,start) if raising else le(expr,old,start)):
                    array[slot] = expr
                    changed = True
                    if steps is not None:
                        steps.append((rule,index))
            for dest,other,rule in ((a,b,2),(b,a,4)):
                expr = sub(low[c],high[other])
                if low[dest]!=expr and le(low[dest],expr,start):
                    low[dest] = expr
                    changed = True
                    if steps is not None:
                        steps.append((rule,index))
                expr = sub(high[c],low[other])
                if high[dest]!=expr and le(expr,high[dest],start):
                    high[dest] = expr
                    changed = True
                    if steps is not None:
                        steps.append((rule+1,index))
        if not changed:
            break
    return low,high


def check_witness(copies, shifts, rows, h, top, low, high):
    assert copies in (1,2) and len(shifts) == DIM
    # The first carry is unchanged when the highest candidate digit decreases.
    assert shifts[0] >= -1
    offsets = [ZERO]*DIM+[scale(copies,top)]
    for i,k in zip(range(DIM,0,-1),shifts,strict=True):
        offsets[i] = add(offsets[i],(0,k))
        for j,row in enumerate(rows[i]):
            offsets[j] = sub(offsets[j],scale(k,row))
    assert le(ZERO,offsets[-1])
    upper = sub(h,offsets[-1])
    lower = sub((0,copies),h)
    bounds = subset_sums(offsets[:-1])
    for j in range(MASKS):
        assert le(add(scale(copies,high[j]),bounds[j]),upper)
        assert le(lower,add(scale(copies,low[j]),bounds[j]))


def check_tree(lines, low, high, rows, h, top, tightening_cutoff=None):
    tag,*args = next(lines).split()
    data = list(map(int,args))
    if tag == "X":
        assert not data and inconsistent(low,high)
        return 1
    if tag == "W":
        check_witness(data[0],data[1:],rows,h,top,low,high)
        return 1
    assert tag == "C"
    subset,lower,slope,offset = data
    assert 1<=subset<MASKS and lower in (0,1)
    yes = update(low,high,subset,lower,(slope,offset),start=tightening_cutoff)
    no = update(low,high,subset,1-lower,(slope,offset+(-1 if lower else 1)),start=tightening_cutoff)
    return 1+check_tree(lines,*yes,rows,h,top,tightening_cutoff)+check_tree(lines,*no,rows,h,top,tightening_cutoff)



def verify(path, k, start, stop):
    setup(k)
    assert 0 <= start <= stop < 300
    nodes = boxes = 0
    with path.open() as stream:
        for r in range(start, stop+1):
            rows = affine_rows(r)[:k-1]
            expect = affine_rows(r)[k-1]
            for i, row in enumerate([*rows,expect]):
                assert len(row) == i
                check_canonical(row,rows)
            for full in (1,0):
                cap = rows[-1] if full else expect[:DIM]
                top = sub(expect[-1],(0,full))
                assert le(ONE,top)
                for i,(lo,hi) in enumerate(expected_boxes(minus_one(cap,rows),rows)):
                    entry = next(stream).split()
                    assert entry[0] == "B"
                    assert list(map(int,entry[1:])) == [
                        r,full,i,*top,*(v for pair in (*lo,*hi) for v in pair),
                    ]
                    boxes += 1
                    nodes += check_tree(stream,subset_sums(lo),subset_sums(hi),rows,(300,r),top,200)
        assert not stream.read()
    return boxes,nodes
