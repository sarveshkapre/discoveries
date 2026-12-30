"""Integer checks for the Quet paper, using only Python 3.10+."""
from math import comb
from random import Random
from jumps import direct, value, jump, evaluate, literal, polynomial


def nested_table(prefix):
    """Independent propagation using sums of squared lags at three scales.

    If b=a[a[i]], c=a[b], each of a[a[i+1]]-b indices in the next
    block has a step from a length-a[i] interval of constants.
    No use of interpolation, the jump polynomials or root finding.
    """
    q=1
    u=1
    D=E=F=-1
    dsum=energy=0
    checked=0
    for i in range(1,10**6+1):
        while prefix[q+1]<=i:
            q+=1
        g=prefix[q]
        assert i>=g and u==prefix[i]
        assert (u*u-D)%2==0
        v=(u*u-D)//2
        assert (v*v-E)%2==0
        w=(v*v-E)//2
        assert (w*w-F)%2==0
        z=(w*w-F)//2
        for n,b in ((u,v),(v,w),(w,z)):
            if n<len(prefix):
                assert prefix[n]==b
        err=i*i-2*u
        dsum+=err
        assert D==-1+(i**3-i)//3-i*err+dsum+energy
        if i in (1,2,3,4,5,6,10,41,100,173,250,500,999,10**3,10**4,10**5,10**6):
            assert value(w)==z
            assert value(w+v//2)==z+(v//2)*w
            checked+=2
        energy+=(i-g)**2
        D+=g*g
        E+=g*u*u
        F+=u*(g*v*v+g*(g-1)*u*v+g*(g-1)*(2*g-1)//6*u*u)
        u+=g
    print('Block endpoint identity and lag sums through i=1000000.')
    print('Independent nested-index comparisons:',checked,'last index:',w+v//2)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    rng=Random(187)
    prefix=direct(10**6+2)
    assert prefix[1:17]==[1,2,4,6,10,14,20,26,32,38,48,58,68,78,92,106]
    assert prefix[10**6] == 499532052190
    sample=set(range(1,1001))
    for _ in range(900):
        sample.add(rng.randrange(1,10**6+1))
    for x in prefix[1:]:
        if x>=10**6:
            break
        sample.update(i for i in (x-1,x,x+1) if i>0)
    for n in sorted(sample):
        assert value(n,2)==prefix[n] and value(n,3)==prefix[n]
    print('Exact terms vs direct iteration at two depths:',len(sample),'indices.')
    for k in range(5):
        for _ in range(15):
            x=tuple(rng.randrange(0,4) for _ in range(k))
            t=rng.randrange(13 if k<4 else 5)
            assert literal(t,x)==jump(t,x)==evaluate(polynomial(x),t)
    for k in range(1,6):
        for _ in range(4):
            x=tuple(rng.randrange(1,80) for _ in range(k))
            t=(1<<k)+rng.randrange(20)
            y=tuple(x[j]+jump(t,x[:j]) for j in range(1,k))
            assert jump(t+1,x)-jump(t,x)==jump(x[0],y)
    print('Literal sums, zero inputs and out-of-sample interpolation differences passed.')
    nested_table(prefix)
    for p,k in [(6,2),(12,3),(24,4),(36,4),(45,4),(60,5),(70,5),(100,5)]:
        n=10**p
        a,h=value(n,k,True)
        alt=value(n,k+1)
        assert a==alt
        assert h[-1][1]+h[-1][3]==n and 0<=h[-1][3]<h[-1][2]
        print(f'k={k},{k+1} a(10^{p})={a}')
    print('PASS')


if __name__=='__main__':
    main()
