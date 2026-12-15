"""Construct large CRT supports that pass every necessary prime condition, then decide each exactly."""
import argparse
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import random
from replay import run_gp
from residues import aggregate

HERE=Path(__file__).resolve().parent
PRIMES=(11,13,17,19,23,29,31)


def grids(points):
    s,u,v,c,d=points
    return [[(3-i)*a+i*b for i in range(4)] for a,b in [(s,u),(s,v),(c,d)]]


def expanded(points):
    return set().union(*grids(points))


def compact(four):
    low=min(four)
    g=gcd(*(v-low for v in four))
    return max(four)-low <= 8*g


def corpus():
    gen=random.Random(27603)
    M=prod(PRIMES)
    weights=[(M//p)*pow(M//p,-1,p) for p in PRIMES]
    rows=set()
    while len(rows)<256:
        residues=[]
        for p in PRIMES:
            while True:
                r,c,d=gen.sample(range(2,p),3)
                diagram={v%p for v in expanded((0,1,r,c,d))}
                if len(diagram)==10:
                    residues.append((r,c,d))
                    break
        points=(0,1,*(sum(v*w for v,w in zip(col,weights))%M for col in zip(*residues)))
        if len(set(points))!=5 or len(expanded(points))!=11 or any(map(compact,combinations(points,4))):
            continue
        assert all(len({t%p for t in expanded(points)})==10 for p in PRIMES)
        rows.add(points)
    return sorted(rows)


def rank_check(points):
    for p in (1009,1013,1019,1021,1031,1033,1039):
        g=[[s%p for s in arm] for arm in grids(points)]
        nodes=set().union(*g)
        if len(nodes)==11 and aggregate(p,g,nodes):
            return
    raise AssertionError(f'missing independent rank certificate for {points}')


def main(points):
    source=(HERE/'nodes.gp').read_text()+(HERE/'support.gp').read_text()
    if points:
        print(run_gp(source,['support('+str(points)+')'])[0])
        return
    rows=corpus()
    decisions=run_gp(source,['support('+str(list(p))+')' for p in rows])
    for p,row in zip(rows,decisions):
        if row.strip()!='[0, 1]':
            raise AssertionError((p,row))
        rank_check(p)
    spans=[max(p)-min(p) for p in rows]
    print(f'PASS exact cubic gcd and independent modular rank on {len(rows)} CRT supports; '
          f'primitive spans {min(spans):,} through {max(spans):,} (sample extrema).')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('points',type=int,nargs='*',help='shared vertex, two leaves, two isolated ends')
    args=parser.parse_args()
    if args.points and len(args.points)!=5:
        parser.error('supply five exponents or none for the CRT corpus')
    main(args.points)
