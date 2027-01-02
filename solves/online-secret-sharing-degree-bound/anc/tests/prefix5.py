"""A primal witness for the order-by-order Shannon relaxation at five.

Run with Python 3.10 or newer. No optimizer is used. The entries in
prefix5.txt are integers. Secret entropy 8, individual bound 14.
Each record: arrival count k, comma-separated completed group masks
(or -), and the entropies of old subsets containing k, in mask order.
The character alphabet is DIGITS, starting at zero. Bit 0 means first
arrival, bit 4 means last. Bit 5 is the secret, never a participant.
"""
from pathlib import Path
from itertools import combinations

DIGITS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz+-"
P = (1,2,4,8,16)
S = 32
SECRET, CAP = 8, 14


def families():
    # Non-singletons number at most five by the degree sum. A singleton
    # can occur only on a vertex not in any chosen non-singleton.
    groups = [t for t in range(1,S) if t.bit_count() >= 2]
    for k in range(6):
        for g in combinations(groups,k):
            if any(u & v in (u,v) for u,v in combinations(g,2)):
                continue
            deg = [sum(bool(i & t) for t in g) for i in P]
            if max(deg)>2:
                continue
            free = [i for i,d in zip(P,deg) if not d]
            for j in range(len(free)+1):
                for singles in combinations(free,j):
                    yield g,sum(singles)


def read():
    d = {}
    for line in Path(__file__).with_name('prefix5.txt').read_text().splitlines():
        k,edges,chars = line.split()
        mask = 1 << (int(k)-1)
        g = () if edges=='-' else tuple(map(int,edges.split(',')))
        assert len(chars)==mask and all(v < 2*mask for v in g)
        for t,c in enumerate(chars,mask):
            assert (g,t) not in d
            d[g,t] = DIGITS.index(c)
    return d


def verify():
    d = read()
    used=set()
    count=plain=0
    consistent={}
    for g,singles in families():
        count+=1
        plain+=not singles
        # A singleton holder receives S instead of an old share.
        def entropy(t):
            p=t & 31 & ~singles
            key=(tuple(e for e in g if e < 1<<p.bit_length()), p)
            if p:
                used.add(key)
            old=d[key] if p else 0
            return old + (SECRET if t & (S|singles) and not any(e&p==e for e in g) else 0)
        ranks=list(map(entropy,range(64)))
        assert ranks[0]==0 and ranks[S]==SECRET
        assert all(ranks[i]<=CAP for i in P)
        for a in range(32):
            qualified=bool(singles & a) or any(e&a==e for e in g)
            assert ranks[a|S]-ranks[a]==(0 if qualified else SECRET)
            k=1<<a.bit_length()
            prefix=(tuple(e for e in g if e<k),singles&(k-1),a)
            pair=(ranks[a],ranks[a|S])
            assert consistent.setdefault(prefix,pair)==pair
        # All subsets, with and without the secret, including every overlap.
        for a,x in enumerate(ranks):
            for b,y in enumerate(ranks):
                assert ranks[a|b]>=x
                assert x+y>=ranks[a&b]+ranks[a|b],(g,singles,a,b)
    assert used==d.keys()
    print(f'{plain} families without singletons, {count} in total, {len(d)} entries.')
    print(f'{count*4096} ordered subset pairs passed, cap {CAP}/{SECRET}.')
    print('Order-by-order Shannon feasibility only. This is not a joint distribution.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    verify()
