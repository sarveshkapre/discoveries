"""Two checks on Luschny's A403966 witness using only Python's standard library.
The exact integer check computes Bernoulli numbers with one common denominator.
The residue check below uses the difference table of Akiyama and Tanigawa.
"""
from math import prod, isqrt
from hashlib import sha256

def prime(k):
    return k>=2 and all(k%i for i in range(2,isqrt(k)+1))

def full(N):
    # D is a possible common denominator, tested at every step by exact division.
    D=prod(i for i in range(2,N+1) if prime(i))
    # B1(1)=1/2. For later even n, (n+1)B_n(1)=n+1-sum C(n+1,j)B_j(1).
    z=[D,D//2]
    prim=1
    total=D+z[1]
    target={}
    for n in range(2,N):
        if prime(n):prim*=n
        if n%2: denB=0
        else:
            c=1
            denB=(n+1)*D-D-(n+1)*z[1]
            for i in range(2,n,2):
                c=c*(n+3-i)*(n+2-i)//((i-1)*i)
                denB-=c*z[i]
            denB,r=divmod(denB,n+1)
            assert r==0
        z.append(denB)
        total+=denB*prim
        if n+1 in [3,5,7,9,11,13,15,1587,1588,1589,1590]:
            out,r=divmod(total*(prim*(n+1) if prime(n+1) else prim),D)
            assert r==0
            target[n+1]=out
    return target

def modular(N,p):
    assert N<p and prime(p)
    q=p**3
    table=[]
    x=1
    acc=0
    result=[]
    for n in range(N):
        table.append(pow(n+1,-1,q))
        for j in range(n,0,-1):
            table[j-1]=j*(table[j-1]-table[j])%q
        if prime(n):x=x*n%q
        acc=(acc+x*table[0])%q
        result.append((acc*x*(n+1 if prime(n+1) else 1))%q)
    return result

if __name__=='__main__':
    import sys
    if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(20000)
    p=1709
    a=full(1590)
    b=modular(1590,p)
    assert [a[i] for i in range(3,16,2)]==[11,49,493,-977,26003,-17220271,1034880779]
    for i,v in a.items():
        assert b[i-1]==v%(p**3)
        print(i,'digits',len(str(abs(v))),'mod p^3',v%(p**3),'mod p^2',v%(p*p))
    assert p*p==2920681
    assert a[1589]==a[1590] and a[1589]%(p*p)==0
    assert a[1589]//(p*p)%p==276
    print('OK',p,'has valuation two in A403966(1589)')
    print('SHA256 of the signed decimal integer without newline',sha256(str(a[1589]).encode()).hexdigest())
