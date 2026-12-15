"""Compute the layer-count Gram matrix and its order-two character analogue."""
import argparse
from itertools import combinations
from pathlib import Path
from sixfold_skeleton import group, shift, pairs
from sixfold_lift import decode


def matrices(short):
    covered = pairs(short)
    degree = [(11 if x<36 else 10)-sum(x in b for b in short) for x in range(0,57,6)]
    degree[-1] //= 2
    gram = [[0]*10 for _ in range(10)]
    signed = [[0]*9 for _ in range(9)]
    for x,y in combinations(range(57),2):
        if group(x)==group(y) or (x,y) in covered:
            continue
        images = {tuple(sorted((shift(x,k),shift(y,k)))) for k in range(6)}
        if len(images)!=6 or not images.isdisjoint(covered):
            raise ValueError('expected disjoint full pair orbit')
        covered.update(images)
        i,j = x//6,y//6
        gram[i][j] += 1
        gram[j][i] += 1
        if j<9:
            sign = 1 if (x-y)%2==0 else -1
            signed[i][j] += sign
            signed[j][i] += sign
    for i,count in enumerate(degree):
        gram[i][i] += count
        if i<9:
            signed[i][i] += count
    if not all(sum(row)==6*c for row,c in zip(gram,degree)):
        raise ValueError('layer degree and pair budgets disagree')
    return degree,gram,signed


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('skeletons',type=Path)
    p.add_argument('standard',type=Path)
    p.add_argument('signed',type=Path)
    a=p.parse_args()
    with a.standard.open('w') as ordinary, a.signed.open('w') as signed:
        for line in a.skeletons.read_text().splitlines():
            s,g,h=matrices(decode(line))
            print(*s,*sum(g,[]),file=ordinary)
            print(*sum(h,[]),file=signed)
