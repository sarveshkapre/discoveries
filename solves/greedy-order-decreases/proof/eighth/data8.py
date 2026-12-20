"""Eighth-term data. Run python3 -I -B data8.py 94 95 4123 4124."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from seventh import formula as previous

def table(name):
    for line in (HERE/name).read_text(encoding="ascii").splitlines():
        if line and not line.startswith("#"):
            yield tuple(map(int,line.split()))

LAST = {}
for i, row in enumerate(table("eighth-digits.tsv")):
    r, *rest = row
    assert r==i and len(rest)==14
    LAST[r]=tuple(zip(reversed(rest[:7]),reversed(rest[7:]),strict=True))
assert len(LAST)==600

def affine_rows(r):
    """Rows of (slope,constant) in n for h=600n+r, units first."""
    assert 0<=r<600
    u, v = previous.digits(r), previous.digits(r+600)
    rows=[()] + [tuple((y-x,x) for x,y in zip(i,j,strict=True))
                  for i,j in zip(u,v,strict=True)]
    return tuple(rows+[LAST[r]])

def continuation(h):
    """Use the polynomial continuations of every lower term, even at a small h."""
    n,r=divmod(h,600)
    w=previous.continuation(h)
    w.append(sum((a*n+b)*x for (a,b),x in zip(LAST[r],w,strict=True)))
    return w

def starts():
    rows=list(table("starts.tsv"))
    assert [r for r,_ in rows]==list(range(600))
    assert all(1<=n<=24 for _,n in rows)
    return dict(rows)

def finite_orders():
    start=starts()
    return sorted(r+600*n for r in range(600)
                  for n in range(start[r]) if (n,r)!=(0,0))

def corrections():
    rows=list(table("exceptions.tsv"))
    assert [h for h,x in rows]==sorted({h for h,x in rows})
    assert all(x!=continuation(h)[-1] for h,x in rows)
    return dict(rows)

def terms(h,exceptions):
    w=previous.terms(h)
    return (*w, exceptions[h] if h in exceptions else continuation(h)[-1])

if __name__=="__main__":
    exc=corrections()
    for arg in sys.argv[1:]:
        print(arg,*terms(int(arg),exc))
