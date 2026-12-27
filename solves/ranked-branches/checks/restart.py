"""Uniformity and dependence checks for the restart after a size cut."""
from itertools import product
from math import comb, factorial, prod
from collections import Counter


def decompose(a,m):
    """Encode a parent list by its prefix, interleaving and local lists."""
    colors = list(range(m))
    indices = [0]*m
    lists = [[] for _ in range(m)]
    for p in a[m-1:]:
        family = colors[p]
        colors.append(family)
        lists[family].append(indices[p])
        indices.append(len(lists[family]))
    prefix = a[:m-1]
    return prefix,tuple(colors[m:]),tuple(map(tuple,lists))


def rejoin(prefix,word,lists):
    """Inverse map, also checking that later children stay in their family."""
    m=len(prefix)+1
    members=[[i] for i in range(m)]
    a=list(prefix)
    for c in word:
        j=len(members[c])-1
        p=lists[c][j]
        assert 0<=p<=j
        a.append(members[c][p])
        members[c].append(len(a))
    return tuple(a)


def check(n,m):
    by_word=Counter()
    by_size=Counter()
    for a in product(*(range(j) for j in range(1,n))):
        old,w,trees = decompose(a,m)
        assert rejoin(old,w,trees)==a
        by_word[w]+=1
        by_size[tuple(len(t)+1 for t in trees)]+=1
    for w,freq in by_word.items():
        # Every possible family of lists occurs once per prefix.
        assert freq==factorial(m-1)*prod(factorial(x) for x in Counter(w).values())
    assert len(by_size)==comb(n-1,m-1)
    assert len(set(by_size.values()))==1
    return sum(by_size.values())


def tail(n,m,b,j):
    t=n-1-j*(b-1)
    return comb(t,m-1) if t>=m-1 else 0


def count_bounds():
    total=0
    for n in range(2,61):
        for m in range(2,n+1):
            denominator=comb(n-1,m-1)
            for b in range(1,n+1):
                one=tail(n,m,b,1)
                both=tail(n,m,b,2)
                assert both*denominator <= one**2
                assert (denominator-one)*(n-1) <= (m-1)*(b-1)*denominator
                total+=1
    # Conditioning on total size matters. The events can be strictly dependent.
    assert tail(5,3,2,2)*comb(4,2)<tail(5,3,2,1)**2
    return total


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    print(sum(check(n,m) for n in range(1,9) for m in range(1,n+1)),
          'history and cutoff pairs through eight vertices.')
    print(count_bounds(), 'exact composition and negative covariance checks.')
