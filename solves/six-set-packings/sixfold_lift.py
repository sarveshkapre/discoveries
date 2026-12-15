"""Lift each layer-count matrix by using exact cover on the unused pair orbits."""
import argparse
from itertools import combinations
from pathlib import Path
from sixfold_skeleton import group, orbit, pairs, shift


def decode(line):
    return [tuple(x for x in range(57) if int(w, 16) >> x & 1) for w in line.split()]


def unsigned_orientation(vector):
    for value in vector:
        if value:
            return tuple(-x for x in vector) if value<0 else tuple(vector)
    return tuple(vector)


def parity_signature(word):
    vector = [0]*9
    for x in word:
        if x<54:
            vector[x//6] += 1 if x%2==0 else -1
    return unsigned_orientation(vector)


class Lifter:
    def __init__(self, short):
        self.short = short
        used = pairs(short)
        pair_ids = [[-1]*57 for _ in range(57)]
        total = 0
        for x, y in combinations(range(57), 2):
            if group(x) == group(y) or (x,y) in used or pair_ids[x][y] != -1:
                continue
            images = {tuple(sorted((shift(x,k),shift(y,k)))) for k in range(6)}
            if len(images) != 6 or not images.isdisjoint(used):
                raise ValueError('not a short-orbit skeleton')
            for u,v in images:
                pair_ids[u][v] = pair_ids[v][u] = total
            total += 1
        if total != 225:
            raise ValueError('expected 225 unused full pair orbits')
        self.pair_ids = pair_ids
        self.cache = {}
        self.parity_cache = {}

    def candidates(self, counts):
        if counts in self.cache:
            return self.cache[counts]
        choices = []
        for layer,count in enumerate(counts):
            if not count:
                continue
            points = range(6*layer, min(57,6*layer+6))
            options = list(combinations(points,count))
            if not choices:
                options = [a for a in options if a[0] == 6*layer]
            choices.append(options)
        # Extending one layer at a time cuts incompatible pairs before full enumeration.
        possibilities = [((),frozenset())]
        for options in choices:
            new = []
            for block,old in possibilities:
                for extra in options:
                    new_ids = [self.pair_ids[x][y] for x in block for y in extra]
                    new_ids.extend(self.pair_ids[x][y] for x,y in combinations(extra,2))
                    ids = old.union(new_ids)
                    if -1 not in ids and len(ids) == len(old)+len(new_ids):
                        new.append((block+extra,ids))
            possibilities = new
        by_support = {}
        for word,indices in possibilities:
            by_support.setdefault((indices, parity_signature(word)), word)
        self.cache[counts] = [(key[0], word) for key, word in by_support.items()]
        return self.cache[counts]

    def signed_candidates(self, row, pattern):
        if row not in self.parity_cache:
            buckets = {}
            for ids,word in self.candidates(row):
                buckets.setdefault(parity_signature(word),[]).append((ids,word))
            self.parity_cache[row] = buckets
        return self.parity_cache[row].get(unsigned_orientation(pattern), [])

    def solve(self, rows, limit, signs=None):
        columns = [0]*240
        options = []
        full = (1<<240)-1
        for i,row in enumerate(rows):
            candidates = self.candidates(row) if signs is None else self.signed_candidates(row,signs[i])
            if not candidates:
                return 'infeasible',0,None
            for ids,word in candidates:
                items = tuple(sorted(ids))+(225+i,)
                k = len(options)
                options.append((word,items))
                for j in items:
                    columns[j] |= 1<<k
        if not all(columns):
            return 'infeasible',0,None
        # Every exact cover also sums to the all-ones incidence vector over F2.
        basis = {}
        for _,items in options:
            v = sum(1<<j for j in items)
            while v:
                pivot = v.bit_length()-1
                if pivot not in basis:
                    basis[pivot] = v
                    break
                v ^= basis[pivot]
        target = full
        while target:
            pivot = target.bit_length()-1
            if pivot not in basis:
                return 'parity',0,None
            target ^= basis[pivot]
        nodes = 0
        def visit(uncovered,available,path):
            nonlocal nodes
            nodes += 1
            if limit and nodes>limit:
                raise TimeoutError
            if not uncovered:
                return [options[i][0] for i in path]
            remaining = uncovered
            smallest = len(options)+1
            while remaining:
                bit = remaining & -remaining
                remaining ^= bit
                possible = columns[bit.bit_length()-1] & available
                size = possible.bit_count()
                if not size:
                    return None
                if size<smallest:
                    smallest,choices = size,possible
            while choices:
                choice = choices & -choices
                choices ^= choice
                k = choice.bit_length()-1
                removed = 0
                covered = 0
                for j in options[k][1]:
                    removed |= columns[j]
                    covered |= 1<<j
                found = visit(uncovered ^ covered,available & ~removed,path+(k,))
                if found is not None:
                    return found
            return None
        try:
            found = visit(full,(1<<len(options))-1,())
        except TimeoutError:
            return 'capped',nodes,None
        if found is None:
            return 'infeasible',nodes,None
        expanded = [*self.short,*(b for word in found for b in orbit(word))]
        if len(expanded)!=101 or len(set(expanded))!=101 or len(pairs(expanded))!=1515:
            raise AssertionError('invalid expanded solution')
        if any(len(set(map(group,b)))!=6 for b in expanded):
            raise AssertionError('invalid group intersection')
        return 'witness',nodes,expanded


if __name__=='__main__':
    from collections import Counter
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('skeletons',type=Path)
    parser.add_argument('matrices',type=Path)
    parser.add_argument('witness',type=Path)
    parser.add_argument('--signs',type=Path)
    parser.add_argument('--limit',type=int,default=10000)
    parser.add_argument('--skip',type=int,default=0)
    parser.add_argument('--take',type=int,default=0)
    args=parser.parse_args()
    skeletons=args.skeletons.read_text().splitlines()
    previous=None
    stats=Counter()
    nodes=0
    matrices = args.matrices.read_text().splitlines()
    records = args.signs.read_text().splitlines() if args.signs else matrices
    for i,line in enumerate(records,1):
        if i<=args.skip:continue
        if args.take and i>args.skip+args.take:break
        signs = None
        if args.signs:
            matrix_id,*entries=map(int,line.split())
            if len(entries)!=135:raise ValueError('wrong sign matrix width')
            signs=[tuple(entries[j:j+9]) for j in range(0,135,9)]
            line=matrices[matrix_id-1]
        index,*cells=map(int,line.split())
        if len(cells)!=150:raise ValueError('wrong matrix width')
        if previous!=index:
            lifter=Lifter(decode(skeletons[index-1]))
            previous=index
        rows=[tuple(cells[j:j+10]) for j in range(0,150,10)]
        status,explored,witness=lifter.solve(rows,args.limit,signs)
        nodes+=explored
        stats[status]+=1
        if witness:
            args.witness.write_text('$BASE=16\n'+''.join(f'{sum(1<<x for x in b):x}\n' for b in witness))
            break
        if i%50==0:print('matrix',i,dict(stats),'nodes',nodes,flush=True)
    print('results',dict(stats),'nodes',nodes,flush=True)
