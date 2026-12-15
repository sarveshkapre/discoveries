"""Count extensions by their four neighborhood profiles, then check the odd-step construction."""
from itertools import product,combinations,permutations
from math import comb,factorial,perm

def profiles():
    # Red inside each block, green across paired blocks, blue between halves.
    result=[]
    for r in range(9):
        for g in range(9-r):
            b=8-r-g
            result.append((r,g,b,comb(8,r)*comb(8-r,g)))
    return result

def crossing(M):
    # Explicit paths at the smaller split. Internal positions from left
    # and right are independent triples. Record edge multiplicities.
    h=perm(M-1,3)
    if M==8:
        used=[[0]*M for _ in range(M)]
        for x,y in product(permutations(range(1,M),3),repeat=2):
            a=(0,*x)
            b=(*y,0)
            for i in range(4):
                used[a[i]][b[i]]+=1
                if i:used[a[i]][b[i-1]]+=1
        assert sum(map(sum,used))==7*h*h
        assert max(map(max,used))==h*h//(M-1)
        assert used[0][0]==0 and used[1][1]*(M-1)**2==5*h*h
    return h*h

def extensions():
    rows=profiles()
    assert sum(r[-1] for r in rows)==3**8
    pairs=[]
    P,Q=crossing(8),crossing(16)
    for x,y in product(rows,repeat=2):
        score=(comb(x[0],2)+comb(y[0],2))*factorial(6)+x[1]*y[1]*P
        pairs.append((score,x[2]+y[2],x[3]*y[3]))
    best=3**64
    weight=total=types=0
    for a,b,c in pairs:
        for i,j,k in pairs:
            score=a+i+b*j*Q
            total+=c*k
            if score<best:
                best=score
                weight=types=0
            if score==best:
                weight+=c*k
                types+=1
    assert total==3**32 and best==factorial(8)//2
    assert weight==4*9*(9**2+2*9*(2**8+8*2**7-9))
    print('profiles',len(rows)**4,'assignments',total,'minimum',best)
    print('optimal profiles',types,'optimal assignments',weight)
    print('paths with fixed endpoints at splits of size 8 and 16:',P,Q)
    for d in range(7):
        m=comb(8-d,2)*factorial(6)
        assert (7-d)*P>=7*m and (15-d)*Q>=15*m
    assert P>=7*720 and Q>=15*20160

def witness(a,b,L):
    assert b%a==0
    d=b//a
    assert d%2==0 and L%2==1 and L>=d+1
    # At each stage the top edge is the last adjacent pair before the
    # final descending rail. The two rails are disjoint.
    h=(L-d-1)//2
    cycle=[*range(d-1),*((j+1)*d-1 for j in range(h+1)),
           *((j+1)*d for j in range(h,-1,-1))]
    cycle=[a*i for i in cycle]
    assert len(cycle)==len(set(cycle))==L
    assert {abs(x-y) for x,y in zip(cycle,cycle[1:]+cycle[:1])}=={a,b}
    assert max(cycle)==b*(h+1)<=b*(L-1)//2
    return cycle

def all_steps():
    total=0
    for k in range(1,11):
        for L in range(2**k+1,2**k+64,2):
            N=2**(k-1)*(L-1)+1
            for i,j in combinations(range(k+1),2):
                c=witness(2**i,2**j,L)
                assert max(c)<N
                total+=1
                if k==3 and L==9:print('steps',2**i,2**j,'cycle',*c)
    print('pairs checked across 10 palettes and 32 lengths each',total)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    extensions()
    all_steps()
