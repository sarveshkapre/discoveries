"""Independent scan from the literal forbidden values. Uses only Python 3."""
from itertools import accumulate

def direct(s,d,N):
    # a[0] is a sentinel. Store every forbidden value as soon as the
    # final summand is known. No inverse recurrence is used by this loop.
    a=[0]; F=set(); x=1
    while len(a)<=N:
        if x not in F:
            a.append(x)
            if len(a)-1>(s-1)*d:
                F.add(sum(a[-1-r*d] for r in range(s)))
        x+=1
    return a

def verify(s,d,N):
    a=direct(s,d,N)
    h=[v-i for i,v in enumerate(a)]
    mass=list(accumulate(h))
    P=d*s*(s-1)//2
    C=s*d*d-(s-1)*d*(d+1)//2-d*P
    M=N-s*d
    B=[mass[n+s*d]-mass[n]-n*d for n in range(M+1)]
    assert min(B)>=C and max(B)==0
    defects=[]
    for j in range(1,M+1):
        cut=sum(a[j+r*d] for r in range(s))-j
        D=cut-s*j
        assert 0<=D<=P-1 and D*s>=P-s*(s-1)
        if s==3 and d==3:assert 1<=D<=8
        assert cut>=a[j+(s-1)*d]-j+1
        if cut<=N:assert h[cut]<j
        if cut<N:assert h[cut+1]>=j
        assert C-B[h[j]]<=B[j]
        defects.append(D)
    assert max((n-1)//s-h[n] for n in range(1,N+1))==(P+s-2)//s
    if (s,d)==(3,3):print('0,3,6 observed range',min(defects),max(defects))
    return M

if __name__=='__main__':
    print('triples checked',sum(verify(s,d,max(7000,d*s*(s-1)//2+s+1)) for d in (1,2,3,4,5,6,7,8,9,10,13,21,25,33,36,50,68,97,144) for s in (3,4,5,6,7,9,11,18,23)))
