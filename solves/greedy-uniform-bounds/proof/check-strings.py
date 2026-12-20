"""Exact small checks on the two translated families in Section 7.

These examples test the boundary counting in the model. The estimates
relating the model to the integer sequence are proved in the article.
Use Python 3.10 or newer, with assertions. No imports outside the standard
library are needed.
"""
from itertools import product

def counts(d,g,n,swap=False,closed=False):
    # epsilon=1/n. Units of 1/(4*g*n) make every coordinate integral.
    den=4*g*n
    e=den//n
    step=den//g
    theta=(g%2)*(step//2)
    z=theta if d==3 else step//2-theta
    if swap:z=step//2-z
    height=den//2+4*e
    slots=d-2
    unit=den//(2 if d==4 else 1)
    p=unit//2-e
    # Translate down until each minimum is zero. A first coordinate
    # then vanishes in one of two phases. Each horizontal minimum
    # is attained by one of the two families. In dimension four there
    # are two half-grid parities, which we check separately.
    for u in (0,step//2):
        for xy in product((0,unit-p),repeat=slots):
            for parity in range(1 if d==3 else 2):
                a=[0,0]
                for s in (0,1):
                    for ij in product(range(-1,3),repeat=slots):
                        if d==4 and (sum(ij)-parity)%2:continue
                        x=[r+i*unit+s*p for r,i in zip(xy,ij,strict=True)]
                        if min(x)<0:continue
                        phase=(u+s*z+(ij[1]*theta if d==4 else 0))%step
                        # The enlarged simplex has size strictly below 1+epsilon.
                        length=den+e-s*height-sum(x)-phase-int(not closed)
                        if length>=0:a[s]+=1+length//step
                yield tuple(a)

def main():
    assert __debug__
    checks=0
    for d,g,n in product((3,4),range(2,257),(17,61,1024,10**6)):
        for a,b in counts(d,g,n):
            assert not (a and b) or a+b<=g,(d,g,n,a,b)
            checks+=1
    # The strict inequality in the simplex size matters.
    assert any(a and b and a+b>2 for a,b in counts(3,2,17,closed=True))
    # Deliberately lose the interlacing in dimension four.
    assert any(a and b and a+b>2 for a,b in counts(4,2,1024,True))
    assert any(a and b and a+b>3 for a,b in counts(4,3,1024,True))
    assert any(a and b and a+b>3 for a,b in counts(3,3,1024,True))
    print(checks,'translations checked. Detected one boundary error and all three incorrect phases.')

if __name__=='__main__':main()
