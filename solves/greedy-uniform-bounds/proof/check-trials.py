"""Independent finite test for trials at the fifth term.

This uses exact integer intervals on old counts. No limiting lattice or
parametric optimization is used. The tests are examples, not a proof for
all g. Python 3.10+ and assertions enabled.
"""
from itertools import product

if not __debug__:
    raise RuntimeError('Assertions required.')

def weights(g,m,a):
    h=g*m-a
    assert g>=4 and m>=2*g and 1<=a<=g
    Q=(h+1)//2
    U=h//2
    A=max(1,(g+1)//2*m-Q)
    B=h-g-a+2
    D=U-g+1
    W=B*m+a
    F=Q*W+D*m+A
    return h,A,B,D,Q,W,F

def trial(g,m,a):
    h,A,B,D,Q,W,F=weights(g,m,a)
    N=(g*m+1)//2
    L=g*m//2
    eta=g%2
    M=m//2
    if (A>=2 if not eta else A>M):
        R=h//5
        return (A-M if eta else 1,L-g+1-R,R,N-a)
    i=g//3
    return (eta*(M+1),(g//2+i+eta)*m-g+1-2*i-2*eta,
            i*m+(a+1)//2+1+eta*(M-1),N-a)

def max_count(g,m,a,Y):
    h,A,B,D,Q,W,F=weights(g,m,a)
    c,P,R,T=Y
    X=c+P*m+R*W+T*F
    assert 0<=c<m and 0<=P<=B and 0<=R<=Q and 0<T<=h and 3*X>h*F
    # Relative to the first old part, write differences as
    # s*Y + i*K2 + j*K3 + k*K4. Bound the coefficients successively
    # by the last, third, second, and first coordinates. Round outwards.
    bmax=h*F//X
    kmax=h+bmax*T
    jmax=h+bmax*R+Q*kmax
    imax=(h+bmax*c+a*jmax+A*kmax)//m
    for it in range(25):
        kmax=min(kmax,(h+bmax*R+jmax)//Q)
        jmax=min(jmax,(h+bmax*P+D*kmax+imax)//B)
        imax=min(imax,(h+bmax*c+a*jmax+A*kmax)//m)
    assert jmax<100 and kmax<100
    best=0
    for b in range(1,bmax+1):
        groups=[]
        for s,j,k in product(range(b+1),range(-jmax,jmax+1),range(-kmax,kmax+1)):
            t=s*T-k
            z=s*R-j+Q*k
            y=s*P+j*B+k*D
            x=s*c+j*a+k*A
            if abs(t)>h or abs(z)>h or abs(y)>h+imax:continue
            groups.append((s,x,y,z,t))
        # In a violating set, cancel common old counts first, and use
        # as origin the old part of a representation containing b copies
        # of X. Reduce its first coordinate modulo m. Replacing m ones
        # by w_2 can only free budget. Keep the original set of rows.
        # There is some zero in each column of that set.
        for v in {-t for *_,t in groups if t<=0}:
            g1=[r for r in groups if 0<=v+r[4]<=h]
            for u in {-z for *_,z,t in g1 if z<=0}:
                g2=[r for r in g1 if 0<=u+r[3] and u+r[3]+v+r[4]<=h]
                if not any(r[0]==b for r in g2):continue
                for f in {(-r[1])%m for r in g2}:
                    if f+u+v+b>h:continue
                    events={}
                    for s,x,y,z,t in g2:
                        quotient,w=divmod(x+f,m)
                        # A row has counts (w+jm,V+y+quotient-j,u+z,v+t),
                        # and b-s copies of X, where V is the free second
                        # coordinate of the origin.
                        Y0=y+quotient
                        room=h-(b-s)-w-(u+z)-(v+t)
                        for j in range(room//m+1):
                            lo=max(0,j-Y0)
                            hi=min(h-b-f-u-v,room-Y0-j*(m-1))
                            if lo>hi:continue
                            events[lo]=events.get(lo,0)+1
                            events[hi+1]=events.get(hi+1,0)-1
                    count=0
                    for x in sorted(events):
                        count+=events[x]
                        best=max(best,count)
                    assert count==0
                    if best>g:return best
    return best

def test(g,m,a):
    y=trial(g,m,a)
    x=max_count(g,m,a,y)
    lo=max_count(g,m,a,(*y[:3],y[3]-1))
    assert x==g<lo,(g,m,a,x,lo)

if __name__=='__main__':
    count=0
    for g in range(24,50):
        for a in range(1,g+1):
            for mu in (0,1):
                test(g,32*g+mu,a)
                count+=1
    for g in (64,65,128,129):
        for a in sorted({1,2,3,4,5,g//2,g-1,g}):
            for mu in (0,1):
                test(g,32*g+mu,a)
                count+=1

    assert count==1962
    print("Checked 1962 admissible trials and 1962 rejected reductions.")
