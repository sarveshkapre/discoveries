#!/usr/bin/env python3
"""Check the ten-state Cartier certificate and independently replay residues."""
from argparse import ArgumentParser
from pathlib import Path
import sys

Q = {(0,0):1, (1,0):2, (0,3):1, (1,3):2, (3,2):2}
START = Q | {(0,1):1, (0,4):1}
T = ((1,2,3),(1,4,5),(2,3,3),(3,3,3),(4,6,7),
     (8,3,7),(4,3,9),(4,5,7),(8,5,9),(8,6,9))
O = (1,1,1,0,1,2,1,1,2,2)

def mul(a,b):
    c = {}
    for (i,j), x in a.items():
        for (k,l), y in b.items():
            ix = i+k, j+l
            c[ix] = (c.get(ix,0) + x*y) % 3
    return {k:v for k,v in c.items() if v}

def states():
    sq = mul(Q,Q)
    nums, trans = [START], []
    for a in nums:
        row = []
        prod = mul(a,sq)
        for d in range(3):
            b = {((i-d)//3,(j-d)//3):v for (i,j),v in prod.items()
                 if i % 3 == j % 3 == d}
            if b not in nums: nums.append(b)
            row.append(nums.index(b))
        trans.append(tuple(row))
    assert tuple(trans) == T
    assert tuple(p.get((0,0),0) for p in nums) == O
    assert len({tuple(O[i] for i in row) for row in T}) == len(T)
    assert all(O[row[0]] == O[j] for j,row in enumerate(T))
    return nums

def residue(n):
    j=0
    while n:
        n,d=divmod(n,3)
        j=T[j][d]
    return O[j]

def recurrence(limit):
    c,d=[1],[1]
    for n in range(1,limit+1):
        c.append(1 if n==1 else d[n//3-1] if n%3==0 else 0)
        d.append(-sum(c[j]*d[n-j] for j in range(1,n+1))%3)
    return c

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--through',type=int,default=4096)
    p.add_argument('--published',type=Path,help='OEIS A397244 b-file')
    args=p.parse_args()
    if args.through<0: p.error('--through must be nonnegative')
    ns=states()
    for n,c in enumerate(recurrence(args.through)):
        assert residue(n)==c, (n,c,residue(n))
    print(f'{len(ns)} Cartier states and all 30 transitions verified.')
    print(f'Independent reciprocal recurrence agrees through index {args.through}.')
    if args.published:
        if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
        data={}
        for l in args.published.read_text().splitlines():
            l=l.partition('#')[0].strip()
            if not l: continue
            n,c=map(int,l.split())
            assert n not in data and residue(n)==c%3, n
            data[n]=c
        assert sorted(data)==list(range(len(data)))
        print(f'Published A397244 coefficients match, indices 0..{len(data)-1}.')

if __name__=='__main__':
    main()
