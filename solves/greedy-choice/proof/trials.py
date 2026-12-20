"""Modified prefixes for 2 <= g <= 8. All arithmetic is exact.
A Lin(a,b) denotes a*n+b on the full tail of positive integers n.
"""
from itertools import product
from math import gcd

if not __debug__:raise RuntimeError('Assertions required.')

class Lin(tuple):
    # Ordered by slope first. Operations on these pairs are exact for
    # every sufficiently large n in the current progression.
    def __new__(cls,a,b):
        return tuple.__new__(cls,(a,b))
    def __lt__(x,y):
        if isinstance(y,int):y=(0,y)
        return tuple.__lt__(x,y)
    def __le__(x,y):
        if isinstance(y,int):y=(0,y)
        return tuple.__le__(x,y)
    def __gt__(x,y):
        if isinstance(y,int):y=(0,y)
        return tuple.__gt__(x,y)
    def __ge__(x,y):
        if isinstance(y,int):y=(0,y)
        return tuple.__ge__(x,y)
    def __add__(x,y):
        if isinstance(y,int):return Lin(x[0],x[1]+y)
        return Lin(x[0]+y[0],x[1]+y[1])
    __radd__=__add__
    def __neg__(x):return Lin(-x[0],-x[1])
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return -x+y
    def __mul__(x,c):
        assert isinstance(c,int)
        return Lin(x[0]*c,x[1]*c)
    __rmul__=__mul__
    def __abs__(x):return -x if x<0 else x
    def __floordiv__(x,y):
        if isinstance(y,int):
            if x[0]%y:raise Split(abs(y)//gcd(y,x[0]))
            return Lin(x[0]//y,x[1]//y)
        assert y[0]>0
        n,r=divmod(x[0],y[0])
        return n-int(not r and x[1]<n*y[1])
    def __mod__(x,y):return x-(x//y)*y
    def __divmod__(x,y):return x//y,x%y
def lin(x):return Lin(0,x) if isinstance(x,int) else x
class Split(Exception):pass
def prefix(g,m,a,j,shift,w):
    h=g*m-a
    Q=(h+1)//2
    A=max(Lin(0,1),(g+1)//2*m-Q)
    B=h-g-a+2
    D=h//2-g+1
    return h,(m,-1,0,0),(a+w,B,-1,0),(A+shift,D+j+w,Q-w,-1)

def fail(g,m,a,V,j=0,shift=0,w=0):
    # If the new term fails, return g+1 distinct (s,i,j,k) witnessing it.
    # Cancel common old counts. Reduce the origin's first count modulo m
    # with a carry to the second count. The original rows stay available.
    h,K2,K3,K4=prefix(g,m,a,j,shift,w)
    # Working with h/3<T, so b<=2. A point in the layer with most X
    # is the translate origin. Find a column minimum successively.
    c,P,R,T=V
    assert 3*T>h
    A,D,Q,_=K4
    B=K3[1]
    # Safe bounds by eliminating coordinates from the right.
    for b in (1,2):
        if b*T>h:break
        typ=[]
        for s,k in product(range(b+1),range(-5,6)):
            w=s*T-k
            if not -h<=w<=h:continue
            for j in range(-6,7):
                z=s*R+k*Q-j
                y=s*P+k*D+j*B
                if abs(z)>h or abs(y)>h+2*g+15:continue
                x=s*c+j*K3[0]+k*A
                typ.append((s,j,k,w,z,y,x))
        for t in sorted({-u[3] for u in typ if u[3]<=0}):
            W=[u for u in typ if 0<=u[3]+t<=h]
            if max(u[0] for u in W)<b:continue
            for z in sorted({-u[4] for u in W if u[4]<=0}):
                WZ=[u for u in W if 0<=u[4]+z<=h-u[3]-t]
                if not WZ or max(u[0] for u in WZ)<b:continue
                for x in sorted({-u[6]%m for u in WZ}):
                    if t+z+x+b>h:continue
                    opt=[]
                    for s,j,k,w,v,l,c0 in WZ:
                        d=h-(b-s)-(w+t)-(v+z)
                        q,x0=divmod(c0+x,m)
                        for n in range(lin(d-x0)//m+1):
                            y=l+q-n
                            lo=max(0,-y)
                            hi=min(h-b-x-z-t,d-x0-n*m-y)
                            if lo<=hi:
                                opt.append((lo,hi,(s,n-q,j,k)))
                    if len(opt)<=g:continue
                    # The largest overlap of intervals occurs at a left end.
                    for y in sorted({l for l,u,row in opt}):
                        good=[r for l,u,r in opt if l<=y<=u]
                        if len(good)>g and min(r[0] for r in good)==0 and max(r[0] for r in good)==b:
                            keep=[min(good),max(good)]
                            for r in good:
                                if r not in keep and len(keep)<=g:keep.append(r)
                            return tuple(keep)
    return None


def basic_trials():
    # On these rows the two fourth-term changes are 1 and m.
    total=0
    for g in range(3,9):
        for j in range(1+g%2):
            for a in (range(2,g,2) if j else [1] if g%2 else [1,3]):
                for mu in ([j] if g%2 else [0,1]):
                    m=Lin(2,mu)
                    h=g*m-a
                    t=h-g*m//2-j
                    d2=2*(g//3)+int(g%6==5)
                    r=(g-d2)*m//2+int(g==3 and j==1)-int(g==4)
                    p=g*m//2-g+1+j-r
                    c=a//2 if j else 1
                    assert fail(g,m,a,(c,p,r,t),j,1-j) is None
                    assert fail(g,m,a,(c,p,r,t-1),j,1-j) is not None
                    total+=1
                    if g==4:
                        H,_,K3,K4=prefix(g,m,a,0,1,0)
                        L3,L4,L5=K3+(0,),K4+(0,),(c,p,r,t,-1)
                        def sub(u,v):
                            return tuple(x-y for x,y in zip(u,v))
                        R=[(0,)*5,sub(L4,L3),sub(L5,L4),sub(L5,L3)]
                        assert -sum(map(min,zip(*R)))>=H
    return total


def other_trials():
    for mu in range(2):
        m=Lin(2,mu)
        V=(m//2+1,m//2,m//2-2+mu,m)
        assert fail(2,m,1,V,w=1) is None
        assert fail(2,m,1,V[:-1]+(m-1,),w=1) is not None
    for mu in range(3):
        m=Lin(3,mu)
        r=4*m//3+1
        V=(m//3,4*m-7-r,r,4*m-1)
        assert fail(8,m,1,V,shift=2*m//3-1) is None
        assert fail(8,m,1,V[:-1]+(4*m-2,),shift=2*m//3-1) is not None
    return 5


# Sixth term after the special fifth row for g=8.
# In units of 1/192 the three projected generators are
# (192,0,0), (96,96,0), (64,32,96). The step in the
# remaining coordinate is 24 and the phases are 0,16,8.
def lifts(items,step):
    for anchor in sorted({v for v,record in items}):
        options=[]
        for v,record in items:
            k=(anchor-v+step-1)//step
            while v+k*step-anchor<=192:
                options.append((v+k*step-anchor,record+(k,)))
                k+=1
        yield options


def six(X=144,Y=48,Z=44,T=52,U=4):
    assert T>=48
    checks=0
    for Zs in lifts([(j*Z,(j,)) for j in range(4)],96):
        ys=[(j*Y+32*k,(j,k,z)) for z,(j,k) in Zs if z+j*T<=192]
        for Ys in lifts(ys,96):
            xs=[(j*X+64*k+96*l,(j,k,l,z,y))
                for y,(j,k,z,l) in Ys if y+z+j*T<=192]
            for Xs in lifts(xs,192):
                rows=[]
                for x,(j,k,l,z,y,i) in Xs:
                    L=192-x-y-z-j*T
                    if L>=0:
                        rows.append((j,x,y,z,L,(j*U+8*k+16*l)%24))
                for boundary in (False,True):
                    for ref in sorted({r[-1] for r in rows if not boundary or not r[0]}):
                        active=[]
                        for j,x,y,z,L,c in rows:
                            first=(c-ref)%24
                            if boundary and j:
                                if min(x,y,z)==0:
                                    continue
                                if first==0:
                                    first=24
                            n=(L-first+23+int(boundary and j==0))//24
                            if n>0:
                                active.append((j,x,y,z,n))
                        if not any(r[0] for r in active) or not any(not r[0] for r in active):
                            continue
                        if boundary and any(min(r[i] for r in active if not r[0])>0
                                            for i in (1,2,3)):
                            continue
                        if sum(r[4] for r in active)>8:
                            return False, (active,ref,boundary)
                        checks+=1
    return True,checks


def main():
    k=basic_trials()+other_trials()
    ok,n=six()
    assert ok,n
    assert not six(T=51)[0]
    print(k,'affine fifth rows and',k,'lowered controls')
    print(n,'sixth tests and one lowered control')


if __name__=='__main__':
    main()
