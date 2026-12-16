"""Witness the failure of each prime contraction of the proposed period."""
from math import gcd,lcm,isqrt
from formula import minimum,upper,width

def proof_test(L):
    M=lcm(*range(1,L+1))
    T=M//2
    nprimes=0
    for p in range(2,L+1):
        if any(p%a==0 for a in range(2,isqrt(p)+1)):continue
        assert T%p==0
        nprimes+=1
        q=p
        while p*q<=L:q*=p
        if q==L:
            assert p==2 and L>=8
            n=M//2
            assert n%L and all(n%i==0 for i in range(1,L))
            # Unchanged maximum savings at N. Every odd order loses at
            # least one saving from the order-two and order-four steps.
            delta=n//2-minimum(n,L)
            k=n//2-delta
            assert k>0 and delta>=1 and n==2*k+2*delta
            assert (n+M//2)%L==0
            if L<=48:
                assert upper(k,L)==n
                assert upper(k+T//p,L)<n+M//2
        elif p==3 and L==6:
            assert upper(3,L)==8 and upper(23,L)==47 and (23-3)%(T//p)==0
        else:
            r=q//p if q!=p else 3 if L==2*p else 2
            assert r>1 and r%(q//p)==0 and r%q
            j=(-pow(M//q,-1,p)*(r//(q//p)))%p
            assert j>0
            k=j*(T//p)
            n=2*k+r
            assert not n%q and n%L and minimum(n,L)<=k
            if L<=24:assert upper(k,L)>2*k+1 and upper(0,L)==1
    return nprimes

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    print('prime contractions checked at every even length 6 to 500:',
          sum(proof_test(L) for L in range(6,501,2)))
