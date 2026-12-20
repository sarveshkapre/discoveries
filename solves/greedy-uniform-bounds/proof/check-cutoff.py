"""The sixth term for fixed g. Exact lower bounds for 3 <= g < 36.

Run with python3 -I -B check-cutoff.py. Each iteration minimizes the
height over a rational polyhedron. A forbidden set of g+1 lattice points,
or an excessive average count, supplies a short list of necessary
alternatives. Every alternative excludes the current point.
"""
from pathlib import Path
from runpy import run_path
from itertools import product
from math import gcd
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

shared = run_path(str(Path(__file__).with_name("check-heights.py")))
for name in ("BASE","old","trial","minimum","mul","dot","normalize","EXTRA"):
    globals()[name] = shared[name]

def lattice(g,b):
    n,p,q,*_=BASE[b]
    d,k,e,f=old(b,g%12)
    return g*p*(24//n)+d, g*q*(24//n)+k,e,f

def layers(g,b,P):
    # every translate with all minima zero via bottom-up coordinates
    x,y,z,t,c,den=P
    N=24*den
    H=g*N;M=H//2
    p,q,e,f=mul(den,lattice(g,b))
    assert t*4>=H
    def options(rows,step):
        seen=set()
        for a,ij in rows:
            off=a%step
            if off in seen:continue
            seen.add(off)
            seq=[]
            for v,L in rows:
                co=(v-off)%step
                while co<=H:
                    u=(co-v+off)//step
                    assert co==v-off+u*step
                    seq.append((co,L+(u,)))
                    co+=step
            yield seq
    J=(H-1)//t
    for zz in options([(j*z,(j,)) for j in range(1+J)],M):
        ys=[(j*y+k*q,(j,k,Z)) for Z,(j,k) in zz if Z+j*t<H]
        if not ys or not any(i[0]==0 for _,i in ys):continue
        for yy in options(ys,M):
            xs=[(j*x+k*p+l*M,(j,k,l,Z,Y)) for Y,(j,k,Z,l) in yy if Y+Z+j*t<H]
            if not xs or not any(i[0]==0 for _,i in xs):continue
            for xx in options(xs,H):
                data=[]
                for X,(j,k,l,Z,Y,i) in xx:
                    length=H-X-Y-Z-j*t
                    if length>0:
                        data.append((j,k,l,i,X,Y,Z,length,j*c+k*f+l*e))
                if not data or min(x[0] for x in data) or not max(x[0] for x in data):continue
                if sum(r[-2]+N-1 for r in data)<=(g+1)*N-1-len(data):continue
                assert len({r[:4] for r in data})==len(data)
                yield data

def test(g,b,P):
    den=P[-1];N=24*den
    for data in layers(g,b,P):
        for a in {r[-1]%N for r in data}:
            use=[]
            for j,k,l,i,X,Y,Z,d,F0 in data:
                n=-((F0-a)//N)
                cnt=(d-(F0-a)%N+N-1)//N
                if cnt>0:use.append((j,k,l,i,n,cnt))
            amount=sum(s[-1] for s in use)
            if amount<=g or not use or min(r[0] for r in use) or not max(r[0] for r in use):continue
            # Keep one in each extreme layer, then greedily fill to g+1.
            u=sorted(use,key=lambda r:r[-1],reverse=True)
            while amount>g+1:
                for j,z in enumerate(u):
                    if z[-1]>1 or sum((x[0]==0)==(z[0]==0) for x in u)>1:
                        d=min(amount-g-1,z[-1]-(z[-1]>1))
                        if d==z[-1]:u.pop(j)
                        else:u[j]=z[:-1]+(z[-1]-d,)
                        amount-=d
                        break
                else:raise AssertionError((g,use,u))
            assert sum(r[-1] for r in u)==g+1
            yield tuple(u)

def constraints(g,b,strings):
    p,q,e,f=lattice(g,b)
    H=24*g;M=H//2
    last={};minima=[{} for j in range(4)]
    for j,k,l,i,n,N in strings:
        z=(k*p+l*M+i*H,k*q+l*M,k*M,j*0,n*24+k*f+l*e)
        last[j]=max(last.get(j,-10**9),sum(z)+24*(N-1))
        for d,m in enumerate((0,1,2,4)):
            minima[d][j]=min(minima[d].get(j,10**9),z[m])
    rows=[]
    for j,v in last.items():
        for sel in product(*(m.items() for m in minima)):
            (a,d),(c,h),(u,w),(f,e0)=sel
            r=(a-j,c-j,u-j,-j,f-j,H-v+d+h+w+e0)
            if any(r[:-1]):
                k=gcd(*r)
                rows.append(tuple(m//k for m in r))
            else:assert r[-1]>0
    # This is a disjunction. Keep the weakest bound for a direction.
    return tuple(tuple(-x for x in r) for r in normalize([mul(-1,r) for r in rows]))

def starts(g,b,cap):
    # Fundamental region for X+Y, X-Y and the first phase. Use the
    # two-string inequalities in planes 0 and 1 for j=1, then plane 1
    # for j=2. Each integer translate is considered separately.
    H=24*g;M=H//2
    rows=[(1,1,0,0,0,-M),(-1,-1,0,0,0,-M),(1,-1,0,0,0,-M),(-1,1,0,0,0,-M),
        (0,0,1,-1,0,0),(0,0,-1,-1,0,M),
        (0,0,0,cap.denominator,0,-cap.numerator),(0,0,0,-1,0,H//4),
        (0,0,0,0,1,-24),(0,0,0,0,-1,0)]
    p,q,e,f=lattice(g,b)
    alt=[[],[]]
    for i in (0,1):
        for k in (-1,1):
            v=i*(p+k*q)
            for z in range(-3,2):
                d=v+z*H
                if d+H < -cap or d>cap:continue
                low=H-i*M
                # low+(2i-1)Z-T <= X+kY-d <= H-low-(2i-1)Z+T
                alt[i].append([(-1,-k,2*i-1,-1,0,low+d),(1,k,2*i-1,-1,0,low-H-d)])
    if b==0:
        for a,z in product(*alt):
            yield rows+a+z
        return
    third=[]
    for u in (-1,1):
        for k in (-1,1):
            for m in range(-4,3):
                d0=p+k*q+m*H
                if d0+H < -H or d0>H:continue
                # H-2T-u(2Z-M) <= 2(X+kY)-d0 <= 2T+u(2Z-M)
                third.append([(0,0,-u,0,0,u*(M//2)),
                         (-2,-2*k,-2*u,-2,0,H+u*M+d0),
                         (2,2*k,-2*u,-2,0,-d0+u*M)])
    for a,z,c in product(*alt,third):
        yield rows+a+z+c

def approx(g,b,P):
    # Average over the phase. This gives shorter disjunctions when
    # the three projected coordinates alone exclude the point.
    p,q,e,f=lattice(g,b)
    H=24*g;M=H//2;den=P[-1]
    found=set()
    for data in layers(g,b,P):
        if sum(s[-2] for s in data)<=H*den:continue
        part=data
        n=len(part)
        minima=[{} for _ in range(3)]
        base=(n-1)*H
        sm=0
        for j,k,l,i,*_ in part:
            z=(k*p+l*M+i*H,k*q+l*M,k*M)
            sm+=j
            base-=sum(z)
            for d in range(3):
                minima[d][j]=min(minima[d].get(j,10**9),z[d])
        res=[]
        for sel in product(*(m.items() for m in minima)):
            (a,d),(c,h),(u,w)=sel
            v=(a*n-sm,c*n-sm,u*n-sm,-sm,0,base+n*(d+h+w))
            assert dot(v,P)>0
            if any(v[:-1]):
                k=gcd(*v)
                res.append(tuple(q//k for q in v))
        res=tuple(sorted(set(res)))
        if res not in found:
            found.add(res)
            yield res

def lower6(g,b,H):
    # A saved disjunction is necessary throughout the region. Reuse
    # it if it excludes the next minimizing point.
    n=0
    mem={}
    known=[]
    def visit(rows):
        nonlocal n
        n+=1
        P=minimum(rows,H)
        if P is None:return
        if P not in mem:
            best=None
            for eqs in known:
                if all(dot(v,P)>0 for v in eqs):
                    best=eqs
                    break
            else:
                choices=list(approx(g,b,P))
                if not choices:
                    for S in test(g,b,P):
                        rows0=constraints(g,b,S)
                        assert all(dot(v,P)>0 for v in rows0)
                        choices.append(rows0)
                if choices:
                    best=min(choices,key=lambda rows:(len(rows),-min([dot(v,P) for v in rows]+[10**12])))
                    known.append(best)
            mem[P]=best
        if mem[P] is None:return P
        for q in mem[P]:
            hit=visit(rows+[q])
            if hit:return hit
    for u in starts(g,b,H):
        v=visit(u)
        if v:return v,n
    return None,n


def main():
    total=0
    for g in range(3,36):
        heights=[]
        for b in range(1 if g==3 else 2):
            cap=EXTRA[g,b][3] if (g,b) in EXTRA else (6+b)*g+trial(b,g)[3]
            assert 6*g<=cap<12*g
            v,n=lower6(g,b,cap)
            assert v is None,(g,b,cap,v)
            heights.append(cap)
            total+=n
        x,y=heights[0],heights[-1]
        assert (x==y)==(g in (3,8,10,11,20))
        assert (x>y)==(g in (7,14))
        print(g,x,y,total,flush=True)
    print('65 lower bounds,',total,'systems.')

if __name__=='__main__':
    main()
