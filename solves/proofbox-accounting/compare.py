"""Independent checks of the comparison theorem, using only integer arithmetic."""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from random import Random

@lru_cache(maxsize=65536)
def exact(units, c):
    """Either skip a unit or assign it to one eligible gate."""
    if not units:
        return 0
    u = units[0]
    best = exact(units[1:], c)
    for k,x in enumerate(c):
        if x and (u >> k) & 1:
            best = max(best, 1 + exact(units[1:], c[:k]+(x-1,)+c[k+1:]))
    return best

def total(a,b):
    return tuple(x+y for x,y in zip(a,b))

def cuts(units,n):
    return [sum(bool(u & s) for u in units) for s in range(1 << n)]

def outside(s,vec):
    return sum(x for i,x in enumerate(vec) if not ((s >> i) & 1))

def U(p,l,prices,budget,S):
    """Compute the supported optimum from capacity ranks, not allocation trials."""
    initial = budget
    c = list(l)
    r = exact(p,l)
    used = [0]*len(l)
    for price,i in sorted((v,i) for i,w in enumerate(prices) if (S>>i)&1 for v in w):
        if budget < price:
            break
        c[i] += 1
        t = exact(p,tuple(c))
        if t > r:
            used[i] += 1
            budget -= price
            r += 1
        assert r == t
    assert exact(p,total(l,used)) == r
    assert sum(sum(ps[:v]) for ps,v in zip(prices,used)) <= initial
    return r,tuple(used)

def check(p,q,l,prices,B):
    assert all(tuple(sorted(w))==w and all(t>=0 for t in w) for w in prices)
    n=len(l)
    cuts_q=cuts(q,n)
    choices=[]
    for a in product(*(range(len(w)+1) for w in prices)):
        if sum(sum(w[:x]) for w,x in zip(prices,a))>B:
            continue
        c=total(l,a)
        choices.append((a,exact(p,c),exact(q,c)))
    target=max(x-y for a,x,y in choices)
    opt=[]
    for s,f in enumerate(cuts_q):
        r,a=U(p,l,prices,B,s)
        assert not outside(s,a)
        assert r==max(x for b,x,_ in choices if not outside(s,b))
        if all(t==1 for w in prices for t in w):
            full=total(l,[len(w) if (s>>i)&1 else 0 for i,w in enumerate(prices)])
            assert r==min(exact(p,l)+B,exact(p,full))
        opt.append((r-f-outside(s,l),a,f+outside(s,l)))
    assert max(v for v,_,_ in opt)==target
    for v,a,b in opt:
        if v==target:
            c=total(l,a)
            assert exact(q,c)==b and exact(p,c)-exact(q,c)==target
    return target,len(opt),len(choices)

def main():
    tally=[0,0,0]
    def run(*args):
        d,s,x=check(*args)
        tally[0]+=1
        tally[1]+=s
        tally[2]+=x
        return d
    models=list(combinations_with_replacement(range(4),2))
    for p,q in product(models,repeat=2):
        for l in product(range(2),repeat=2):
            for prices in product(((),(1,),(1,1),(0,2),(2,3)),repeat=2):
                for b in range(6):
                    run(p,q,l,prices,b)
    print('Two gates. Instances, supported subproblems and direct choices:',*tally)
    rng=Random(20261215)
    tally[:]=[0,0,0]
    for rep in range(1000):
        d=3+rep%2
        def model():
            return tuple(sorted(rng.randrange(1<<d) for _ in range(rng.randrange(1,7))))
        l=tuple(rng.randrange(3) for _ in range(d))
        prices=tuple(tuple(sorted(rng.randrange(5) for _ in range(rng.randrange(4)))) for _ in range(d))
        run(model(),model(),l,prices,rng.randrange(10))
    print('Three or four gates. Instances, supported subproblems and direct choices:',*tally)
    p,q=(1,1,1,1,2,2),(1,2,2,2,2)
    l=(1,1)
    gaps=[check(p,q,l,((1,3,4),(1,1,1)),b)[0] for b in range(9)]
    assert gaps==[0,1,1,1,2,2,2,2,3]
    print('Two-gate example, increase in exposure for budgets 0 through 8:',*gaps)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    main()
