"""Direct checks in the original model. Standard library only."""
from math import comb
from itertools import combinations

def bound(k):
    return 1 + k+2 + comb(k+2, 2) + 1  # maximum with no six sharing k points

def enumerate_families(n):
    # Complements of intersection-closed families containing the empty set.
    # Equivalently, union-closed families containing the whole n-set.
    # The omitted families are covered on their actual unions.
    full = (1 << n) - 1
    present = [False]*(full+1)
    present[0] = True
    rows = [0]
    covers = [1]*(full+1)  # the whole ground set is the first original row
    total = 0
    maxima = [0]*(n+1)
    sub = [[t for t in range(full+1) if t & m == t] for m in range(full+1)]
    def visit(start, largest):
        nonlocal total
        total += 1
        # largest is the largest size of a subset lying in 6 original rows.
        masks = [full ^ a for a in rows]
        for k in range(largest+1,n+1):
            count = sum(m.bit_count() >= k for m in masks)
            assert count <= bound(k)
            maxima[k] = max(maxima[k],count)
        for a in range(start, full+1):
            if all(present[a & b] for b in rows):
                orig = full ^ a
                level = largest
                for t in sub[orig]:
                    covers[t] += 1
                    if covers[t] >= 6:
                        level = max(level,t.bit_count())
                rows.append(a)
                present[a] = True
                visit(a+1,level)
                present[a] = False
                rows.pop()
                for t in sub[orig]:
                    covers[t] -= 1
    visit(1,-1)
    return total,maxima

def sharp(k,d,u):
    ground = (1 << (k+d)) - 1
    rows = {ground ^ sum(1 << j for j in J)
            for i in range(d+1) for J in combinations(range(k+d),i)}
    rows.update((1 << (k+d+i)) - 1 for i in range(1,u+1))
    assert len(rows) == sum(comb(k+d,i) for i in range(d+1))+u
    assert all(m.bit_count() >= k for m in rows)
    assert all((m|p) in rows for m in rows for p in rows)
    peak = max(sum(m & t == t for m in rows) for t in range(1 << (k+d+u)) if t.bit_count()==k)
    assert peak == (1 << d)+u

def direct(n):
    # Exhaustive independent implementation for n <= 4, without complements.
    full = (1 << n) - 1
    total, maxima = 0, [0]*(n+1)
    for mask in range(1 << full):
        fam = {a for a in range(full) if mask >> a & 1} | {full}
        if any((a | b) not in fam for a in fam for b in fam):
            continue
        total += 1
        for k in range(n+1):
            if all(sum((a & t) == t for a in fam) < 6
                   for t in range(full+1) if t.bit_count() == k):
                maxima[k] = max(maxima[k], sum(a.bit_count() >= k for a in fam))
    return total, maxima

if __name__ == '__main__':
    for n in range(6):
        total,maxima = enumerate_families(n)
        if n <= 4:
            assert (total,maxima) == direct(n)
        print(n,total,maxima)
        for k in range(n-2):
            assert maxima[k] == bound(k)
    for d in range(2,6):
        for u in range(d):
            for k in range(6):
                sharp(k,d,u)
    print('84 constructions passed')
