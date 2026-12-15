"""Independently test the 13-class construction using maximal cliques and set packing."""
import argparse
from itertools import combinations
from pathlib import Path

from steiner_data import read_designs


def large_classes(words):
    # Bron–Kerbosch lists maximal disjoint collections. Recover every size 7..9
    # subcollection from these, including non-maximal color classes.
    masks = [1 << i for i in range(len(words))]
    neighbors = [sum(m for v,m in zip(words,masks) if not v & w) for w in words]
    classes = {k: set() for k in (7,8,9)}

    def maximal(chosen, candidates, excluded):
        if len(chosen) + candidates.bit_count() < 7:
            return
        if not candidates:
            if not excluded:
                for k in range(7,len(chosen)+1):
                    classes[k].update(sum(c) for c in combinations(chosen,k))
            return
        pivot = (candidates | excluded) & -(candidates | excluded)
        todo = candidates & ~neighbors[pivot.bit_length()-1]
        while todo:
            bit = todo & -todo
            adj = neighbors[bit.bit_length()-1]
            maximal(chosen + (bit,), candidates & adj, excluded & adj)
            candidates ^= bit
            excluded |= bit
            todo ^= bit

    maximal((),sum(masks),0)
    return classes


def possible(classes):
    # With t9 nines and t8 eights one needs t8+2*t9 >=7. For each possible
    # mix separately, determine whether enough disjoint sevens can coexist.
    def packs(pool, need, occupied):
        if need == 0:
            yield occupied
            return
        for i, row in enumerate(pool):
            if len(pool)-i < need:
                break
            if not occupied & row:
                yield from packs(pool[i+1:], need-1, occupied | row)

    nines, eights, sevens = (sorted(classes[k]) for k in (9,8,7))
    for a in range(min(11,len(nines))+1):
        for used9 in packs(nines,a,0):
            available = [c for c in eights if not c & used9]
            for b in range(max(0,7-2*a), min(13-a,len(available),(99-9*a)//8)+1):
                for used in packs(available,b,used9):
                    need = max(0,98 - (9*a+8*b+6*(13-a-b)))
                    if need > 13-a-b:
                        continue
                    left = [c for c in sevens if not c & used]
                    if next(packs(left,need,used),None) is not None:
                        return True
    return False


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    args = parser.parse_args()
    survivors = []
    total = 0
    for total, words in enumerate(read_designs(args.archive),1):
        if possible(large_classes(words)):
            survivors.append(total)
    print('designs',total,'survivors',survivors)
