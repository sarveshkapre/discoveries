"""Literal area oracle and exact recurrence checks. Run with Python 3.9 or newer."""
from itertools import product
from collections import Counter
from functools import cache

@cache
def factor(d):
    return 5**(d+1) * 3**(30-d)

def check(word, literal=True):
    u=[0]
    for a in word:u.append(u[-1]+a)
    b=min(u)
    H=max(u)-b
    assert H<=30
    counts=Counter()
    bank=[0]*(H+2)
    past=set()
    prev=False
    A=0
    U=W=0
    for t,x in enumerate(u[:-1]):
        if word[t]<0:
            prev=False
        else:
            hit=(x-1,A-(x-1)*t+1) in past
            if literal:
                assert hit==any(u[j]==x-1 and sum(u[j:t])-(t-j)*u[j]==-1 for j in range(t))
            U+=1
            W+=hit
            counts[x,hit,prev]+=1
            for r in range(H+2):
                d=r+b-1-x
                bank[r]+=max(0,2*d-3)+5*((d==2 and not hit) or (d==1 and prev))-hit*(3*(d==0)+(d==1))-2*(d==-1 and prev)
                assert bank[r]>=0
            prev=hit
        past.add((x,A-x*t))
        A+=x
    for y in range(b-1,b+H):
        lhs=sum(bank[k]*factor(y-b+1-k) for k in range(y-b+2))
        rhs=sum(v*(-3*(y-x+1)*factor(0)+int(not h)*27*factor(y-x)//5) for (x,h,p),v in counts.items() if x<=y)
        assert 0<=lhs<=rhs
    assert 5*U*factor(0)<=9*(U-W)*factor(max(0,H-1))
    return U,W,H

def power(v,m):
    n=len(v)
    return [1,-1]*(3*n)+[-1,1]*(3*n)+([1]+[1,-1]*n+[-1,-1]+v*3+[1])*m

def main():
    c=0
    for n in range(15):
        for w in product((-1,1),repeat=n):
            check(w)
            c+=1
    print("Checked",c,"walks literally through 14 steps",flush=True)
    v=[1,-1,-1,1]
    for m in [8,8,8]:
        a,b,z=check(v,False)
        n=len(v)
        v=power(v,m)
        U,W,H=check(v,False)
        assert len(v)==12*n+m*(5*n+4) and U*2==len(v) and W>=m*(n+3*b)
        assert sum(v)==0 and H<=max(3,z)+1
        print(len(v),U,W,H,"lower guarantee",m*(n+3*b),flush=True)

if __name__=='__main__':
    if not __debug__:raise ValueError("assertions required")
    main()
