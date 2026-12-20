"""Integer checks for the sharper fifth-term digit limits.

Orders with m large relative to g. Uses the independent representation
counter from Section 9.5. The controls exercise both sides of the
boundary, including a change of one in a lower digit.
"""
from math import isqrt
from pathlib import Path
from runpy import run_path

mod = run_path(str(Path(__file__).with_name('check-trials.py')))
weights, max_count = mod['weights'], mod['max_count']
if not __debug__:
    raise RuntimeError('Assertions must be enabled.')

def trial(g,m,a):
    b=isqrt(m)
    h,A,B,D,Q,W,F=weights(g,m,a)
    T=h-g*m//2
    r,eta=divmod(g,2)
    M=m//2
    d=(a+1)//2
    if A > (M if eta else 1):
        i=g//3
        twice=2*i+int(g%6==5)
        R=((g-twice)*m+1)//2+b
        c=A-M if eta else 1
        return (c,g*m//2-g+1-R,R,T)
    if not eta and g%4==0 and a==1:
        t=g//4
        return 2,3*t*m-6*t,t*m-1,T
    if not eta:
        i=r//2
        c=(2*i+2-r)*m//2-b
        return (c,(r+i+1)*m-g-2*i-c,(i+1)*m-c+d+1,T)
    i=(g+1)//4
    return M+1,(r+i+1)*m-g-1-2*i,i*m+M,T

def test(g,m,a):
    Y=trial(g,m,a)
    c,p,r,t=Y
    assert max_count(g,m,a,Y)<=g,(g,m,a,Y)
    assert max_count(g,m,a,(c,p,r,t-1))>g
    A=weights(g,m,a)[1]
    if A>(m//2 if g%2 else 1):
        Z=(c,p+2*isqrt(m),r-2*isqrt(m),t)
    elif g%4==0 and a==1:
        Z=(c,p,r-1,t)
    elif g%2:
        Z=(c,p,r-1,t)
    else:
        Z=None
    if Z is None:return 0
    assert max_count(g,m,a,Z)>g,(g,m,a,Z)
    return 1

def active(n,P,Q,a,b,c,H):
    # Group integer points of the CLOSED simplex by the translate of
    # layer zero. Each entry records the layer, the point, and the room.
    groups={}
    for j in range(n//H+1):
        for z in range(n-j*H+1):
            k,Z = divmod(z-j*c,n//2)
            for y in range(n-j*H-z+1):
                l,Y = divmod(y-j*b-k*Q,n//2)
                for x in range(n-j*H-z-y+1):
                    _,X = divmod(x-j*a-k*P-l*(n//2),n)
                    room = n-j*H-z-y-x
                    groups.setdefault((X,Y,Z),[]).append((j,(x,y,z),room))
    result=[]
    ties=0
    for rows in groups.values():
        t=sum(r for j,p,r in rows)
        assert t<=n
        old=sorted(p for j,p,r in rows if j==0)
        if t<n or not old or len(old)==len(rows):
            continue
        ties+=1
        if all(min(p[i] for p in old)==0 for i in (0,1,2)):
            assert sum(r for j,p,r in rows if j==0)==n
            result.append(tuple(old))
    print("Scale",n,"mixed ties",ties,"with zero minima",len(result))
    return ties,sorted(result)

def check_boundary():
    I=[
      ((0,0,0),(0,12,0),(4,2,6),(6,6,0),(12,0,0)),
      ((0,0,6),(2,4,0)),
      ((0,6,0),(6,0,0)),
    ]
    II=[((0,0,0),(0,0,24),(0,24,0),(12,12,0),(24,0,0))]
    assert active(12,4,2,9,3,3,3)==(14,I)
    for a,b in [(7,5),(5,7)]:
        assert active(24,18,6,a,b,5,7)==(6,II)

def main():
    check_boundary()
    n=k=0
    for g in (*range(24,54),64,65,66,67,128,129,130,131,255,256):
        for a in (range(1,g+1) if g<54 else sorted({1,2,3,4,g//2,g-1,g})):
            for m in (g**4+1,g**4+2):
                k+=test(g,m,a)
                n+=1
    assert n==2450 and n+k==4802
    print('Checked', n,'trials and', n+k,'lowered alternatives.')

if __name__=='__main__':
    main()
