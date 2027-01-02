"""An independent three-symbol dealer on four people, over an odd prime field.

Each form is a dictionary from independent coordinates to field coefficients.
Slots 0,1,2 contain the secret. All other slots contain private randomness.
"""
from collections import Counter
from itertools import combinations
from finite import require, rank, antichains, elts
from pair import comb


def packets(groups, p=3, fault=None):
    def form(i):
        return {i: 1}

    def sum_forms(*args):
        return comb(p, *((1, a) for a in args))

    def sub(a, *rest):
        return comb(p, (1, a), *((-1, x) for x in rest))

    def minus(u, *rest):
        return [sub(e, *[v[j] for v in rest]) for j, e in enumerate(u)]

    def pad(i, j):
        return form(12+3*i+j)

    s = [form(i) for i in range(3)]
    u = [[form(3+3*i+r) for r in range(3)] for i in range(3)]
    slots = {}
    issued = []
    active = [frozenset(elts(g)) for g in groups if g.bit_count() > 1]
    last = 3
    old = []
    path = None
    for i in range(3):
        fresh = [g for g in active if max(g) == i]
        if not old and len(fresh) < 2 or not fresh:
            if fresh:
                u[i] = minus(s, *(u[j] for j in fresh[0] if j != i))
            for j in range(3):
                if j != i:
                    slots[i, j] = (pad(j, i) if j < i and {i, j} not in fresh
                                   else pad(i, j))
            issued.append(u[i]+[slots[i, j] for j in range(3) if j != i])
        elif len(fresh) == 2 and old:
            issued.append(minus(u[0], u[1]))
        elif not old:
            # Endpoints already hold one common symbol and four private ones each.
            a, b = 0, 1
            z = slots[a, b]
            ends = {e: u[e]+[slots[e, 2]] for e in (a, b)}
            issued.append([sub(s[0], z)] +
                          [sub(s[r+1], ends[e][r]) for e in (a, b) for r in range(2)])
            path = z, ends, issued[-1]
        else:
            # B was a member of the opening pair, now B is the center.
            a, b = (0, 1) if 1 in fresh[0] else (1, 0)
            z = u[a][0]
            ends = {a: u[a][1:]+[slots[a, b], slots[a, 2]],
                    2: [sub(s[1], slots[b, a]), sub(s[2], slots[b, 2]), *u[2][:2]]}
            issued.append([z]+ends[2])
            path = z, ends, issued[b]
        old.extend(fresh)

    sides = sorted((g-{last} for g in active if last in g), key=lambda a: (len(a), sorted(a)))
    final = []
    typ = 'no final group'
    if not sides:
        pass
    elif path:
        z, ends, center = path
        a, b = sorted(ends)
        (m, r, v, w), (mm, rr, vv, ww) = ends[a], ends[b]
        if len(sides) == 2:
            typ = 'cycle'
            final = center
        elif len(sides[0]) == 1:
            typ = 'extend path'
            (i,) = sides[0]
            m, r, v, w = ends[i]
            final = minus(s, [z if fault == 'same' else v, m, r])
        else:
            typ = 'triple at path ends'
            final = minus(s, [v, w, r], [vv, mm, m if fault == 'missing' else ww])
    elif len(sides) == 1:
        typ = 'one side'
        final = minus(s, *(u[j] for j in sides[0]))
    elif old and len(old[0]) == 2 and old[0] <= sides[0] | sides[1]:
        l, r = sides
        (a,) = old[0] & l
        (b,) = old[0] & r
        c = 3-a-b
        if l & r or c not in l | r:
            typ = 'split third point'
            final = minus(u[a], u[b], *(u[j] for j in l & r))
        else:
            typ = 'one pair across two sides'
            require(len(l) == 1 and c in r, 'orientation')
            final = [sub(sum_forms(s[0], u[a][0]), slots[a, c]),
                     sub(s[1], u[a][1], slots[a, b]), sub(s[2], u[a][2]),
                     sub(s[1], u[b][1], u[c][1]), sub(s[2], u[b][2], u[c][2])]
            if fault != 'ray':
                final[-1] = sub(final[-1], slots[b, a])
    else:
        l, r = sides
        typ = 'old triple' if old and len(old[0]) == 3 else 'free sides'
        scale = 2 if typ == 'old triple' and fault != 'half' else 1
        joint = sub(s[0], *(u[j][0] for j in l & r),
                    *[slots[i, j] for i in l-r for j in r-l])
        final = [joint] + [comb(p, (1, s[t]), *((-scale, u[j][t]) for j in side))
                           for side in (l, r) for t in (1, 2)]
    issued.append(final)
    return [s if (1 << i) in groups else a for i, a in enumerate(issued)], typ


def check(p, fault=None):
    counts = Counter()
    histories = {}
    for f in antichains(4):
        if any(sum(i in elts(g) for g in f) > 2 for i in range(4)):
            continue
        rows, case = packets(f, p, fault)
        counts[case] += 1
        for i, v in enumerate(rows):
            key = i, tuple(g for g in f if g < 2**(i+1))
            require(len(v) <= 5 and histories.setdefault(key, v) == v, ('history', key))
        for coalition in range(16):
            observed = [r for i in elts(coalition) for r in rows[i]]
            info = rank(observed, p, 0)-rank(observed, p, 3)
            wins = any(coalition & g == g for g in f)
            require(info == (3 if wins else 0), (p, f, case, coalition, wins, info))
    return counts, len(histories)


if __name__ == '__main__':
    for p in [3, 5, 7, 13]:
        counts, prefixes = check(p)
        print(p, sum(counts.values()), 'families,', prefixes, 'prefixes', counts)
    for fault in ['same', 'missing', 'ray', 'half']:
        try:
            check(3, fault)
        except AssertionError as exc:
            print('Rejected', fault, exc)
        else:
            raise AssertionError(('missed negative control', fault))
