"""Exact limiting eighth heights. No external packages or data files.

Run with Python 3.10+ and a C++20 compiler. The integer simplex
calculation proposes nonnegative multipliers, checked again below.
The search for separating collections proposes lists of lattice
points, checked independently before they contribute any inequalities.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm,prod
from pathlib import Path
import os
import subprocess
import tempfile
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

A = ((12,), (6,6), (4,2,6), (9,3,3,3))
B = ((48,), (24,24), (36,12,24), (14,10,10,14))
# The last generator, the trial offset, the target height, and a common
# denominator for the offset and height. All other entries are integral.
cases = [
    (A+((8,0,5,1,4),),     (-37,-7,-1,-7,-6),16,5),
    (B+((30,3,15,9,15),),   (-786,-114,-69,-240,-153),210,18),
    (B+((31,3,14,9,15),),   (-69,-34,-88,-13,-35),47,4),
    (B+((43,3,18,11,15),),  (-101,-29,-62,-15,-36),45,4),
    (B+((44,2,18,11,15),),  (-314,-86,-177,-73,-109),135,12),
    (B+((46,5,19,11,15),),  (-114,-36,-54,-24,-38),46,4),
    (B+((47,5,19,10,15),),  (-132,-70,-11,-11,-26),34,3)
]
expected_cells = [2409,3518,2360,6333,7822,7833,7102]


def reduce_vector(x,L):
    y=list(x)
    for i in reversed(range(len(L))):
        k=y[i]//L[i][i]
        for j in range(i+1):
            y[j]-=k*L[i][j]
    return tuple(y)


def violation(L,V,quick=False):
    # A shared shift can be chosen one coordinate at a time from
    # the last to the first. Try each possible coordinate minimum
    # modulo the diagonal and keep all representatives above it.
    D=V[-1]
    H=L[0][0]*D
    T=V[-2]
    assert T>0

    def visit(points,i):
        if i<0:
            if sum(length for j,x,length in points)>H:
                return [(j,x) for j,x,length in points]
            return None
        grid=L[i][i]*D
        W=[(j,x,z,x[i]*D+j*V[i]) for j,x,z in points]
        for t in sorted({p%grid for j,x,z,p in W}):
            next_list=[]
            for j,x,length,p in W:
                k=-((p-t)//grid)
                z=p-t+k*grid
                while z<length:
                    y=tuple(x[h]+k*L[i][h] for h in range(i+1))+x[i+1:]
                    next_list.append((j,y,length-z))
                    k+=1
                    z+=grid
            if not next_list:continue
            # Quick mode is only a search heuristic for a witness.
            if quick and sum(z for j,x,z in next_list)<=H:continue
            found=visit(next_list,i-1)
            if found:return found
        return None

    return visit([(j,(0,)*5,H-j*T) for j in range(1+(H-1)//T)],4)


def upper():
    assert all(reduce_vector(tuple((r+(0,)*(5-len(r)))[i]
        for i in (1,0,3,2,4)),cases[0][0])==(0,)*5
        for r in A+((1,1,4,2,4),))
    for L,v,t,D in cases:
        assert violation(L,v+(t,D)) is None
        assert violation(L,tuple(64*x for x in v)+(64*t-1,64*D))
        print("upper",L[-1],F(t,D*L[0][0]),"lowered trial rejected",flush=True)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def pivot(rows,d=5,lo=0,hi=1):
    # Minimize t with q(x) <= t. All coefficients are integral.
    # Use the slack of the d+1 active rows as coordinates.
    I=tuple(range(d));J=tuple(range(d+1))
    origin=tuple(lo for i in I)+(1,)
    k=max(range(len(rows)),key=lambda i:dot(rows[i],origin))
    M=[tuple(-int(i==j) for i in J)+(lo,) for j in I]+[tuple(int(i==j) for i in J)+(-hi,) for j in I]+[a[:-1]+(-1,a[-1]) for a in rows]
    ids=list(I)+[k+2*d]
    U=[tuple(int(i==j) for i in J) for j in I]+[rows[k][:-1]+(1,)]
    D=1
    for it in range(1000):
        X=[M[i][-1] for i in ids]
        V=tuple(dot(r,X) for r in U)+(D,)
        leave=[j for j in J if U[-1][j]<0]
        if not leave:
            assert all(dot(v,V)<=0 for v in M)
            g=gcd(*V)
            return tuple(i//g for i in V),ids,U[-1]
        p=min(leave,key=lambda j:ids[j] if it>24 else U[-1][j])
        rp=tuple(r[p] for r in U)
        b=-1
        for i,v in enumerate(M):
            if i in ids:continue
            k=dot(v[:-1],rp)
            if k>0:
                w=-dot(v,V)
                assert w>=0
                if b==-1 or w*f<h*k:
                    b,h,f=i,w,k
        assert b>=0
        row=tuple(dot(M[b][:-1],col) for col in zip(*U))
        U=[tuple((-r[p]*D if i==p else r[i]*f-r[p]*row[i])//D for i in J) for r in U]
        ids[p]=b; D=f
    raise ArithmeticError('simplex')


def certify(R,ids,w,k):
    # No assumption about the optimality of the proposed combination.
    assert min(w)>=0 and len(ids)==len(w)==6 and min(ids)>=0
    I=range(5)
    rows=[tuple(-int(i==j) for i in I)+(0,0) for j in I]
    rows+=[tuple(int(i==j) for i in I)+(0,-1) for j in I]
    rows+=[r[:-1]+(-1,r[-1]) for r in R]
    v=tuple(sum(t*rows[j][i] for t,j in zip(w,ids)) for i in range(7))
    assert v[:5]==(0,)*5 and v[-2]<0
    assert v[-1]*k.denominator>=-k.numerator*v[-2]


def extra(c,points,L):
    assert len(points)==len(set(points))
    assert all(j>=0 and reduce_vector(x,L)==(0,)*5 for j,x in points)
    n=L[0][0]
    z=[(j,tuple(p-j*q for p,q in zip(x,c,strict=True))) for j,x in points]
    m=len(z)
    S=sum(j for j,x in z)
    assert S>0
    opts=[]
    for i in range(5):
        # The minimum is attained among lines x-j*u that are not
        # dominated on [0,1]. Test domination at the two endpoints.
        choices={(x[i],j) for j,x in z}
        opts.append([p for p in sorted(choices) if not any(q!=p and q[0]<=p[0]
            and q[0]-q[1]<=p[0]-p[1] for q in choices)])
        assert opts[-1]
    for q in product(*opts):
        value=n*(m-1)-sum(sum(x) for j,x in z)+m*sum(x for x,j in q)
        yield tuple(S-m*j for x,j in q)+(value,),S


def prove_cell(c,R,D,L,T,count):
    # Rows give lower bounds on D times the unknown height.
    x,ids,w=pivot(R)
    if x[-2]*T.denominator >= T.numerator*D*x[-1]:
        certify(R,ids,w,T*D)
        count[0]+=1
        return
    assert x[-2]>0
    v=tuple(-(k*x[-1]+u)*D for k,u in zip(c,x[:5],strict=True))+(x[-2],x[-1]*D)
    pts=violation(L,v,True) or violation(L,v)
    assert pts, (L,c,v)
    count[1]+=1
    # At least one of the affine branches has to hold.
    cuts=list(extra(c,pts,L))
    assert cuts
    for r,S in cuts:
        assert dot(r,x[:5]+(x[-1],))*D>S*x[-2]
        E=lcm(D,S)
        rows=R if E==D else [tuple(z*(E//D) for z in r0) for r0 in R]
        prove_cell(c,rows+[tuple(z*(E//S) for z in r)],E,L,T,count)


def printed():
    import re
    paper=Path(__file__).resolve().parents[1]/"effective.tex"
    text=paper.read_text(encoding="ascii")
    body=text.split(r"\label{list8}")[1].split(r"\end{array}")[0]
    lines=[line.replace(" ","").rstrip("\\") for line in body.splitlines()
           if line.strip().startswith("(")]
    def par(v):
        return "("+",".join(map(str,v))+")"
    assert lines==["&".join([par(L[-1][:-1]),par(v),str(t),str(D),str(F(t,D*L[0][0]))])
                   for L,v,t,D in cases]
    def ratio(i):
        L,v,t,D=cases[i]
        return 180*F(32 if i==0 else 35,1536)*F(t,D*L[0][0])
    assert ratio(0)==1
    printed_set=text.split(r"\label{fivenumbers}")[1].split(r"\end{equation}")[0]
    values={F(int(x),int(y)) for x,y in re.findall(r"\\frac\{(\d+)\}\{(\d+)\}",printed_set)}
    assert {ratio(i) for i in range(1,7)}==values
    assert min(abs(v-1) for v in values)==F(19,6144)
    summary=text.split(r"\label{list8}")[1].split(r"\begin{array}{r|r|r|r}")[1]
    table=[tuple(map(int,re.findall(r"\d+",line))) for line in
           summary.split(r"\end{array}")[0].splitlines() if line.strip()[:1].isdigit()]
    assert len(table)==len(cases)
    return table


def lower(binary,i):
    L,v,t,D=cases[i]
    T=F(t,D)
    assert int(T)==(3 if i==0 else 11) and T.denominator>1
    data=" ".join(str(x) for row in L for x in row)+"\n"
    p=subprocess.run([binary],input=data,text=True,stdout=subprocess.PIPE,check=True)
    lines=p.stdout.splitlines()
    volume,initial,a_max=map(int,lines[0].split())
    assert volume==prod(r[-1] for r in L) and a_max==(5,5,5,4,4,5,4)[i]
    assert len(lines)==1+expected_cells[i]
    cells=set()
    count=[0,0]
    for line in lines[1:]:
        u=list(map(int,line.split()))
        c=tuple(u[:5])
        assert reduce_vector(c,L)==c and c not in cells
        cells.add(c)
        R=[]
        for a,k,y in zip(u[5::3],u[6::3],u[7::3],strict=True):
            assert 1<=a<=a_max and 0<=k<32
            R.append(tuple(1 if k>>j&1 else -a for j in range(5))+(y,))
        # Feasibility is monotone in height. It suffices to exclude
        # heights from the floor of the target up to the target.
        R.append((0,0,0,0,0,int(T)))
        prove_cell(c,R,1,L,T,count)
    assert (volume,len(cells),count[1],count[0])==printed()[i]
    print("lower",L[-1],T,"grid",volume,"initial",initial,
          "cells",len(cells),"combinations",count[0],"splits",count[1],flush=True)


if __name__=="__main__":
    printed()
    upper()
    if sys.argv[1:]==["upper"]:
        sys.exit(0)
    with tempfile.TemporaryDirectory() as work:
        binary=str(Path(work)/"envelopes")
        source=str(Path(__file__).with_name("envelopes.cpp"))
        subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++20",
            "-fsanitize=signed-integer-overflow","-fno-sanitize-recover=all",
            source,"-o",binary],check=True)
        for i in (list(map(int,sys.argv[1:])) or range(len(cases))):
            lower(binary,i)
