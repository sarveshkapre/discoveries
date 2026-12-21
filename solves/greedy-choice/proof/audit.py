"""A second check of the fifth-term trials by translating all four minima.
Uses the unmodified row containing b copies as origin. No interval sweep.
Integers are evaluations at n = 10^6. Every tested affine form has
constant term smaller than 10^6 in absolute value. See the README.
"""
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")

def inputs(n):
    for g in range(2,9):
        for mu in (0,1):
            m=2*n+mu
            if g==2:
                yield g,m,1,1,0,0,(n+1,n,n-2+mu,m)
                continue
            if g%2:
                orders=range(2,g,2) if mu else [1]
            else:orders=[1,3]
            for a in orders:
                j=1-(a%2)
                d=g//3
                r=(g-2*d-(g%6==5))*m//2+(g==3 and j)-(g==4)
                yield g,m,a,0,j,1-j,(a//2 if j else 1,g*m//2+1-g+j-r,r,g*m-a-g*m//2-j)
    for i in range(3):
        m=3*n+i
        yield 8,m,1,0,0,2*m//3-1,(n,4*m-8-4*m//3,4*m//3+1,4*m-1)

def fails(g,m,a,w,j,inc,trial,lower):
    c,P,R,T=trial
    T-=lower
    h=g*m-a
    Q=(h+1)//2
    A=max(1,((g+1)//2)*m-Q)+inc
    B=h-g-a+2
    D=h//2-g+1+j+w
    assert 3*T>h
    # The zero offset must be in the chosen set. Every component
    # of the difference of two rows therefore lies in [-h,h].
    for b in (1,2):
        if b*T>h:continue
        offset=[]
        for s,k,l in product(range(b+1),range(-5,6),range(-6,7)):
            z,t=s*R+k*(Q-w)-l,s*T-k
            if abs(z)>h or abs(t)>h:continue
            for i in range(-2*g-15,2*g+16):
                x=s*c+i*m+l*(a+w)+k*A
                y=s*P-i+l*B+k*D
                v=(t,z,y,x)
                if sum(max(0,r) for r in v)>h-(b-s):continue
                if sum(max(0,-r) for r in v)>h-b:continue
                offset.append((s,v))
        assert len(set(offset))==len(offset)
        def search(items,axis,shift):
            if len(items)<=g or not any(s==b for s,v in items):return False
            if axis==4:return True
            for start in {-v[axis] for _,v in items if v[axis]<=0}:
                u=shift+start
                if u>h-b:continue
                keep=[(s,v) for s,v in items if v[axis]+start>=0 and
                      sum(v[:axis+1])+u+sum(max(0,r) for r in v[axis+1:])<=h-(b-s)]
                if search(keep,axis+1,u):return True
            return False
        if search(offset,0,0):return True
    return False

if __name__=='__main__':
    cases=list(inputs(10**6))
    assert len(cases)==26
    for args in cases:
        assert not fails(*args,0),args
        assert fails(*args,1),args
    print('Independent minima check passed for 26 trials and 26 lowered rows.')
