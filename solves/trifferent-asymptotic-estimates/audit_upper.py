#!/usr/bin/env python3
"""Independent exact checks for the upper-constant refinement.

Enumerations are finite sanity checks. The all-degree inequality is proved in
UpperConstant.lean; the universal combinatorial premises are from Section 3 of
arXiv:2611.33212v1, not inferred from these examples. No original program imports.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
import json


def require(p, msg):
    if not p:
        raise AssertionError(msg)


def word(s):
    return tuple(map(int, s))


def trifferent(code):
    return len(code) == len(set(code)) and all(
        any(a != b and a != c and b != c for a, b, c in zip(*tri))
        for tri in combinations(code, 3))


def tournament_checks():
    result = {}
    for d in range(3, 7):
        pairs = list(combinations(range(d), 2))
        triples = list(combinations(range(d), 3))
        comparisons = []
        for si, ti in combinations(range(len(triples)), 2):
            s, t = set(triples[si]), set(triples[ti])
            both = s & t
            if len(both) == 2:
                a, b = both
                comparisons.append((si, ti, a, b, next(iter(s-t)), next(iter(t-s))))
        hist = Counter()
        witnesses = {}
        for signs in product((-1, 1), repeat=len(pairs)):
            mat = [[0]*d for _ in range(d)]
            for (a, b), v in zip(pairs, signs):
                mat[a][b] = v
                mat[b][a] = -v
            incident = set()
            for si, ti, a, b, c, x in comparisons:
                if mat[c][a]*mat[c][b] == mat[x][a]*mat[x][b]:
                    incident.update((si, ti))
            iso = [set(s) for i, s in enumerate(triples) if i not in incident]
            if d >= 5:
                require(all(not(a & b) for a, b in combinations(iso, 2)), 'isolation disjointness')
            i = len(iso)
            require(19*d + 3*i <= 80 + 2*comb(d, 3), 'local charge')
            hist[i] += 1
            witnesses.setdefault(i, mat)
        result[str(d)] = {'matrices': sum(hist.values()), 'isolation_histogram': dict(hist),
                          'max_isolation_witness': witnesses[max(hist)]}
    return result


def audit_code(code, name):
    require(trifferent(code), name + ': direct triple test')
    n, M = len(code[0]), len(code)
    holes, objects, center_owners = {}, {}, defaultdict(set)
    D = 0
    for q in product(range(3), repeat=n):
        matches = [tuple(i for i in range(n) if w[i] == q[i]) for w in code]
        occ = sum(len(m) == 0 for m in matches)
        require(occ <= 2, name + ': box occupancy')
        D += occ == 2
        if occ:
            continue
        pairs = {j: tuple(i for i, m in enumerate(matches) if m == (j,)) for j in range(n)}
        require(all(len(p) <= 2 for p in pairs.values()), name + ': at most two contacts')
        J = tuple(j for j, p in pairs.items() if len(p) == 2)
        seen = []
        for S in combinations(J, 3):
            outside = tuple(q[i] for i in range(n) if i not in S)
            key = (S, outside)
            members = frozenset(i for j in S for i in pairs[j])
            require(len(members) == 6, name + ': six contacts')
            centers = frozenset(tuple(code[i][j] if j in S else q[j] for j in range(n))
                                for i in members)
            if key in objects:
                require(objects[key]['members'] == members, name + ': object consistency')
                require(objects[key]['centers'] == centers, name + ': center consistency')
            else:
                objects[key] = {'members': members, 'centers': centers, 'representations': set()}
            objects[key]['representations'].add(q)
            for r in centers:
                center_owners[r].add(key)
            seen.append(key)
        holes[q] = (len(J), seen)
    adjacency = {o: set() for o in objects}
    for os in center_owners.values():
        for a, b in combinations(os, 2):
            if len(set(a[0]) & set(b[0])) == 2:
                adjacency[a].add(b)
                adjacency[b].add(a)
    H, H0 = len(objects), sum(not a for a in adjacency.values())
    isolated_total = 0
    active_by_object = defaultdict(set)
    histogram = Counter()
    for q, (d, seen) in holes.items():
        seen = set(seen)
        i = sum(not(adjacency[o] & seen) for o in seen)
        histogram[d, i] += 1
        for o in seen:
            if adjacency[o] & seen:
                active_by_object[o].add(q)
        cap = (0 if d < 3 else 1 if d == 3 else 4 if d == 4 else d//3)
        require(i <= cap, name + ': local cap')
        isolated_total += i
    require(all(len(o['representations']) == 3 for o in objects.values()), name + ': 3 representations')
    require(all(len(active_by_object[o]) == bool(adjacency[o]) for o in objects), name + ': coherence')
    A = sum(d for d, _ in holes.values())
    B = sum(comb(d, 3) for d, _ in holes.values())
    Z = len(holes)
    require(B == 3*H, name + ': triple count')
    require(isolated_total == 2*H+H0, name + ': isolation count')
    require(19*A+3*H0 <= 80*Z, name + ': refined charge')
    pair_D = pair_A = 0
    for x, y in combinations(code, 2):
        k = sum(a == b for a, b in zip(x, y))
        pair_D += 2**k
        pair_A += k*2**(k-1) if k else 0
    require(D == pair_D and A == pair_A, name + ': pair identities')
    projection_A = 0
    for k in range(n+1):
        for S in combinations(range(n), k):
            multiplicities = Counter(tuple(w[i] for i in S) for w in code)
            agreeing = sum(v*(v-1)//2 for v in multiplicities.values())
            projection_A += k*agreeing
            require(2*agreeing >= Fraction(M*M, 3**k)-M, name + ': collision inequality')
    require(A == projection_A, name + ': weighted projection identity')
    for K in range(n+1):
        S1 = sum((Fraction(k*comb(n, k), 3**k) for k in range(K+1)), Fraction())
        S2 = sum(k*comb(n, k) for k in range(K+1))
        require(M*M*S1-M*S2 <= 2*A, name + ': cutoff inequality')
        require(19*(M*M*S1-M*S2) <= 160*Z, name + ': finite bound')
    return {'name': name, 'n': n, 'M': M, 'Z': Z, 'D': D, 'A': A,
            'H': H, 'H0': H0, 'degree_isolation_histogram':
            {f'{d},{i}': v for (d, i), v in sorted(histogram.items())},
            'charge_slack': 80*Z-19*A-3*H0, 'all_cutoffs_verified': n+1}


def main():
    six = tuple(map(word, ('000', '111', '222', '012', '120', '201')))
    tetra = tuple((a, b, (a+b)%3, (a+2*b)%3) for a, b in product(range(3), repeat=2))
    eight = tuple(map(word, ('0001','0020','0211','1022','1111','2102','2110','2222')))
    examples = [(six, 'six'), (tetra, 'tetracode'), (eight, 'four-coordinate-square')]
    for d in (5, 6):
        code = tuple(tuple(0 if i == j else (s if i < j else -s) % 3 for j in range(d))
                     for i in range(d) for s in (1, -1))
        examples.append((code, f'ordered-star-{d}'))
    abstract = [(4,4)]*17 + [(6,2)]*2
    require(sum(d for d, i in abstract) == 80, 'abstract A')
    require(sum(i for d, i in abstract) == 72, 'abstract I')
    require(sum(comb(d,3) for d, i in abstract) == 108, 'abstract B')
    require(all(19*d+3*i == 80+2*comb(d,3) for d,i in abstract), 'abstract tight local charge')
    result = {'status': 'PASS', 'scope': 'finite audits, not proof of universal geometric premises',
              'tournaments': tournament_checks(),
              'codes': [audit_code(c,n) for c,n in examples],
              'abstract_moment_certificate': {'Z':19, 'A':80, 'H':36, 'H0':0,
                'note':'Moment relaxation only; no code realizing these data is asserted.'}}
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
