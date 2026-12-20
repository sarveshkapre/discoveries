"""Finite examples for the interval transfer in the proof of rigidity.

The proof is algebraic. Here we reconstruct each individual representation
and compute its sum and number of summands in two independent columns.
This tests the endpoint correction and the printed small example.
"""
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def column(m, a, u, p, t, ends):
    # Weights 1, m, um+a. Trial pm+t(um+a).
    # Carry c3 is 0,0,1. The interval for c2 runs from 0 to ends[s].
    w = u*m+a
    trial = p*m+t*w
    rows = []
    for s, c in enumerate((0, 0, 1)):
        for j in range(ends[s]+1):
            rows.append((s, (-c*a-j*m, s*p-c*u+j, s*t+c)))
    b = tuple(map(max, zip(*(z for s,z in rows))))
    amounts = [[],[],[]]
    sizes = [[],[],[]]
    sums = set()
    for s,z in rows:
        digits = tuple(x-y for x,y in zip(b,z))
        assert min(digits)>=0 and digits not in amounts[s]
        amounts[s].append(digits)
        sizes[s].append(sum(digits)+s)
        sums.add(digits[0]+m*digits[1]+w*digits[2]+s*trial)
    assert len(sums)==1
    return amounts, tuple(map(max,sizes)), sums.pop()


def check():
    source = Path(__file__).with_name("effective.tex").read_text()
    first = column(4,1,9,2,1,(1,0,0))
    last = column(4,1,9,5,1,(0,0,1))
    for s in range(3):
        def tex(a):
            return r",\ ".join(str(x).replace(" ","") for x in a)
        row = str(s)+" & "+tex(first[0][s])+" & "+tex(last[0][s])
        assert row in " ".join(source.split())
    assert first[1] == last[1] == (8,3,10)
    assert (first[2],last[2]) == (119,131)
    tested = boundary = broken = 0
    for g in range(3,16):
        for m, a in product((g+2, 2*g+7, 5*g+6), (1,g//2,g)):
            h = g*m-a
            u = h-g-a+2
            for i in range(1,g-1):
                for j in range(g-1-i):
                    k = g-2-i-j
                    assert k>=0
                    for p,t in product(sorted({h//5,h//3,h//2}), (h//7,h//5)):
                        # The maximizing type in coordinate 2 must stay s=1.
                        if p+j < max(i, 2*p-u+k+m):
                            continue
                        x = column(m,a,u,p,t,(i,j,k))
                        if max(x[1])>h:
                            continue
                        tested+=1
                        boundary+=int(i==1 or j==0 or k==0)
                        y = column(m,a,u,p+m-1,t,(i-1,j,k+1))
                        assert x[1]==y[1]
                        assert y[2]-x[2]==m*(m-1)
                        assert sum(map(len,y[0]))==g+1==sum(map(len,x[0]))
                        # Dropping the -Q correction changes a budget.
                        bad = column(m,a,u,p+m,t,(i-1,j,k+1))
                        broken+=int(x[1]!=bad[1])
    assert tested>0 and boundary>0 and broken==tested
    print("Transfers",tested,"with a singleton group",boundary,
          "uncorrected transfers rejected",broken)


if __name__=="__main__":
    check()
