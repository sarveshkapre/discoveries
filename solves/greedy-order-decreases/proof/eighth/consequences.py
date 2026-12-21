"""Exact period, threshold and monotonicity checks. No numerical interpolation."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from data8 import affine_rows, continuation, terms, corrections, finite_orders, starts, previous

E=previous.E
BEGIN=(2203,2323,2488,2509,2653,2723,2773,2938,3058,3173,3508)


def expand(r):
    """Use n=(h-r)/600. Store rational coefficients in increasing degree."""
    w = [(Q(1),)]
    for row in affine_rows(r)[1:]:
        p = [Q(0)]*(len(row)+1)
        for (a,b), f in zip(row,w,strict=True):
            m = Q(a,600)
            c = b-r*m
            for j,x in enumerate(f):
                p[j] += c*x
                p[j+1] += m*x
        w.append(tuple(p))
    return w


def shift(p, h):
    return tuple(sum(comb(j,i)*p[j]*h**(j-i) for j in range(i,len(p)))
                 for i in range(len(p)))


def evaluate(p,h):
    return sum(c*h**i for i,c in enumerate(p))


def drops(h):
    return (h==94 or h>=101 and (h+1)%30 in E
            or any(h>=d and (h-d)%300==0 for d in BEGIN))

def regular(h):
    return (h+1)%30 in E or h%300 in {d%300 for d in BEGIN}

def verify():
    orders=finite_orders()
    assert len(orders)==1850 and max(orders)==4423
    assert min(starts().values())==1 and max(starts().values())==8
    exc=corrections()
    assert set(exc)<=set(orders) and max(exc)==4123
    print(len(exc),"exceptions")
    rows=[expand(r) for r in range(600)]
    P=[row[-1] for row in rows]
    assert len(set(P))==350
    assert all(rows[r][:7]==rows[r%300][:7] for r in range(600))
    assert all(P[r][-1] == (Q(1219,50625) if r%30 in E else Q(728,28125))
               for r in range(600))
    assert P[1][4]==Q(60211,50625) and P[301][4]==Q(137297,101250)
    assert P[0][6]==Q(224413,675000) and P[120][6]==Q(287533,675000)
    assert all(any(P[r]!=P[(r+p)%600] for r in range(600))
               for p in (120,200,300))
    assert exc[4123]==526808434662001675901385
    assert continuation(4123)[7]==526808434758383564165450
    assert len(set(d%300 for d in BEGIN))==11
    assert all(d%30 not in E and (d+1)%30 not in E for d in BEGIN)
    assert sum(map(regular,range(300)))==61
    assert all(any(regular(r)!=regular(r+p) for r in range(300))
               for p in range(1,300))
    assert [r for r in range(300) if regular(r) and regular(r+1)]==[73,103,109,223,253]
    leading={}
    positive=[]
    for r,p in enumerate(P):
        for n in range(8):
            h=r+600*n
            assert evaluate(p,h)==continuation(h)[-1]
        q=P[(r+1)%600]
        D=[y-x for x,y in zip(p,shift(q,1),strict=True)]
        if r%30 in E:
            assert D[7]==Q(457,253125)
        elif (r+1)%30 in E:
            assert D[7]==-Q(457,253125)
        else:
            assert D[7]==0 and D[6]!=0
            assert D[6]==7*p[7]+q[6]-p[6]
            assert (D[6]<0)==regular(r)
            if D[6]<0:
                leading[r]=84375*D[6]
            else:
                positive.append(84375*D[6])
        base=4124+(r-4124)%600
        sign=-1 if regular(r) else 1
        assert min(sign*x for x in shift(D,base) if x)>0
        assert sign*evaluate(D,base)>0
        assert drops(base)==regular(r) and drops(base+600)==regular(r)
    assert min(positive)==539
    assert leading=={d%300+j:v for d,v in zip(BEGIN,(-9156,-14756,-2464,-5061,
                        -9156,-5061,-9156,-2464,-2464,-5061,-2464),strict=True)
                        for j in (0,300)}
    u=[0]+[terms(h,exc)[7] for h in range(1,4126)]
    assert u[94:96]==[1784452381502,1783862477264]
    assert u[245:247]==[1312382542531419,1441662724905200]
    assert max(h for h in range(1,4125) if drops(h)!=regular(h))==3208
    for h in range(1,4125):
        assert (u[h]-u[h+1])*(1 if drops(h) else -1)>0, h
        if drops(h): assert previous.terms(h+1)[-1]>previous.terms(h)[-1]
    print("Period 600, start 4124, 350 polynomials. All signs passed.")
    print("Decreases have density 61/300 and least period 300 from 3209.")

if __name__=="__main__":
    verify()
