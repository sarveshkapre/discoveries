from math import comb
def branch(poly,b,d):
    n=23+32*b
    return tuple(sum(a*(-1)**(i-j)*comb(n,i-j) for j,a in enumerate(poly) if j<=i<=j+n)%64 for i in range(d,len(poly)+n,2))
S={(1,)}
seen={}
for k in range(1,129):
    b=(5>>(k-1))&1
    S={branch(P,b,d) for P in S for d in (0,1)}
    assert all(P[0] for P in S)
    print(k,len(S),sum(1 for P in S if P[0]==32))
    if k>=3:
        s=frozenset(S)
        if s in seen:
            print('same as',seen[s])
            break
        seen[s]=k
else:raise ValueError
