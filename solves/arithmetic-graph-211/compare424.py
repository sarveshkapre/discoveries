from itertools import permutations,product
from collections import Counter
from math import factorial, prod, isqrt
import sys
def add(k,x,y):
    if k==0: return (x+y)%8
    if k==1: return 4*((x//4+y//4)%2)+(x%4+y%4)%4
    return x^y

def autos(k):
    for row in permutations(range(1,8)):
        a=(0,)+row
        if all(a[add(k,i,j)]==add(k,a[i],a[j]) for i in range(8) for j in range(8)):
            yield a

def domain(k):
    aut=list(autos(k))
    assert len(aut)==[4,8,168][k]
    ans=set()
    for x,y,a,c in product(range(53),range(53),range(1,8),range(8)):
        # x first coordinate of the gap, y first coordinate of the weight of two
        scale=pow(y or x or 1,-1,53)
        u,v=x*scale%53,y*scale%53
        if u>26:u,a=(-u)%53,next(i for i in range(1,8) if add(k,i,a)==0)
        i,j=min((s[a],s[c]) for s in aut)
        ans.add((53*i+u,53*j+v))
    return sorted(ans)

def data(path):
    q={}
    p=[p for p in range(3,68,2) if all(p%d for d in range(2,isqrt(p)+1))]
    with open(path,encoding='ascii') as f:
        for row in f:
            k,d,t,success,*nums=map(int,row.split())
            assert not success and (k,d,t) not in q and len(nums)==len(p) and nums[-1]==nums[-2]==0
            assert all(n>=0 for n in nums)
            assert all(x or not y for x,y in zip(nums,nums[1:]))
            q[k,d,t]=nums
    return p,q

def compare(k):
    p,rows=data('cover37-'+str(k)+'.txt')
    assert sorted(rows)==[(k,d,t) for d,t in domain(k)]
    expected={}
    multiplicities=Counter()
    factor=[]
    for prime in p[:-1]:
        if prime>=17:
            size=211//prime
            multiplicities[size]+=1
        factor.append(prod(factorial(c) for c in multiplicities.values()))
    for key,row in rows.items():
        expected[key]=[n*f for n,f in zip(row,factor)]
    with open('other37-'+str(k)+'.txt',encoding='ascii') as f:
        for line in f:
            g,d,t,*nums=map(int,line.split())
            assert expected.pop((g,d,t))==nums,(g,d,t,nums)
    assert not expected
    print('factor',k,'matched all',len(rows),'representatives','including ordered multiplicities')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions must be enabled')
    for a in sys.argv[1:]:
        if a.startswith('match'):
            compare(int(a[-1])); continue
        if a.isnumeric():
            k=int(a)
            cases=domain(k)
            print(k,len(cases),flush=True)
            with open('params'+str(k)+'.txt','w',encoding='ascii') as out:
                for d,t in cases:print(k,d,t,file=out)
            continue
        p,rows=data(a)
        k=next(iter(rows))[0]
        assert sorted(rows)==[(k,d,t) for d,t in domain(k)]
        print('group',k,'covered',len(rows),'cases')
        print('last primes',Counter(max([2]+[r for r,v in zip(p,n) if v]) for n in rows.values()))
        print('nodes',sum(map(sum,rows.values())))
