"""Evaluate the exact linear construction as sparse matrices over prime fields.

One concrete tie breaking rule chooses the smaller bitmask first and the first
previously completed group or sink. The proof lets the dealer break these ties
in any deterministic way using the current report. The seed names here are
fixed before the order is read. Prefix tests compare the matrices themselves.
"""
from collections import Counter
from itertools import chain, combinations
from random import Random

from finite import elts, maximal_private, mins, rank, require
from pair import families, comb


def build(n, groups, prime, stats, fault=None):
    require(n >= 3 and prime >= n+2, ("size", n, prime))
    h, k, last = n-3, 2*n-4, n-1

    def label(i):
        return 2+i

    def symbol(index):
        return {index: 1}

    def subtract(a, terms):
        return comb(prime, (1, a), *((-1, b) for b in terms))

    def seed(i, column):
        require(0 <= column < 3*h+n+2, ("column", column))
        return symbol(k+i*(3*h+n+2)+column)

    # Ordinary independent lines. Each ticket appears in exactly one group.
    next_ticket = [0]*n
    capacity = [0]*n
    values = {}
    ax, by = symbol(0), symbol(1)
    primary, slot = {}, {}
    prior, sinks = [], []
    counts = Counter()
    views = []
    for v in range(n):
        reports = [elts(e)[:-1] for e in sorted(groups) if e.bit_length() == v+1]
        b = len(reports)
        require(b <= 2, groups)
        packet = []
        capacity[v] = 2-b
        for t in range(h):
            a, b0 = symbol(2+2*t), symbol(3+2*t)
            value = comb(prime, (1, a), (label(v), b0))
            for j in range(2-b):
                packet.append(seed(v, 3*t+j))
            if not b:
                values[v,t] = subtract(value, [seed(v, 3*t+2)])
                packet.append(values[v,t])
            for event,J in enumerate(reports):
                tickets, slopes = [], []
                for i in J:
                    index = next_ticket[i] + sum(i in L for L in reports[:event])
                    require(index < capacity[i], ("overdraw", groups, v, i))
                    r = seed(i, 3*t+index)
                    tickets.append(r)
                    dz = pow(label(v)-label(i), -1, prime)
                    slopes.append(comb(prime, (dz, r), (-dz, values[i,t])))
                x = subtract(value, tickets)
                if not event:
                    values[v,t] = x
                packet.extend((x, subtract(b0, slopes)))
        for J in reports:
            for i in J:
                next_ticket[i] += 1

        # The special plane. Changes at a double finish are simultaneous.
        terminal = v == last
        weak = terminal and not sinks
        patch = weak and b == 1 and bool(prior) and fault != "patch"
        if v != last and b < 2:
            for j in range(last):
                if j == v:
                    continue
                spent = counts[j] and any(j in J for J in reports)
                copy = j < v and j not in sinks and (not spent or fault == "copy")
                slot[v,j] = slot[j,v] if copy else seed(v, 3*h+j)
                packet.append(slot[v,j])
            if not b:
                primary[v] = seed(v, 3*h+n), seed(v, 3*h+n+1)
                packet.extend(primary[v])
        if b == 2:
            L, R = map(set, reports)
            common = L & R
        for event,J in enumerate(reports):
            xs, ys = [], []
            for i in J:
                x,y = primary[i]
                xs.append(x)
                ys.append(y)
                if counts[i] and not weak and fault != "direction":
                    partner = sinks[0] if terminal else v
                    r = slot[i,partner]
                    xs.append(r)
                    ys.append(comb(prime, (label(i), r)))
                    stats["spent"] += 1
            if weak and (b == 2 or patch) and fault != "internal":
                side = set(J)-common if b == 2 else set(J)
                for i,j in combinations(sorted(side),2):
                    require(slot[i,j] == slot[j,i], ("interior", i, j))
                    ys.append(slot[i,j])
                    stats["internal"] += 1
            u, w = subtract(ax,xs), subtract(by,ys)
            if b == 2 or patch:
                c = event if fault != "parallel" else 0
                packet.append(comb(prime, (1,w), (-c,u)))
            else:
                packet.extend((u,w))
                if not terminal:
                    primary[v] = (u,w)
        if b == 2:
            cross = {tuple(sorted((i,j))) for i in L for j in R if i != j}
            for i,j in cross:
                require(slot[i,j] == slot[j,i], ("cross", i,j))
            pieces = [primary[i][0] for i in common]
            pieces += [slot[i,j] for i,j in sorted(cross)]
            packet.append(subtract(ax,pieces))
            stats["last double" if terminal else "prior double"] += 1
            if common:
                stats["common"] += 1
            sinks.append(v)
        if patch:
            J, G = set(reports[0]), set(prior[0])
            pieces = [primary[i][0] for i in G & J]
            pieces += [slot[i,j] for i in J for j in G-J]
            packet.append(subtract(ax,pieces))
            stats["patch"] += 1
        if not b and terminal:
            packet.extend(({},{}))
        if patch:
            packet.append({})
        for J in reports:
            counts.update(J)
            prior.append(tuple(J)+(v,))
        counts[v] = b
        require(len(packet) <= 2*k-1, ("capacity", n,v,groups,len(packet)))
        views.append(packet)
    return views


def verify(n,groups,p,stats,prefixes=None,fault=None):
    k = 2*n-4
    views = build(n,groups,p,stats,fault)
    if prefixes is not None:
        for v,packet in enumerate(views[:-1]):
            report = (v,tuple(sorted(e for e in groups if e.bit_length() <= v+1)))
            require(prefixes.setdefault(report,packet) == packet, ("prefix",report))
    for teams,amount in ((map(elts,groups),k), (maximal_private(n,groups),0)):
        for people in teams:
            rows = list(chain.from_iterable(views[i] for i in people))
            gain = rank(rows,p,0) - rank(rows,p,k)
            what = "recovery" if amount else "privacy"
            require(gain == amount,(what,n,groups,p,people,gain,amount))
            stats[what] += 1
    stats['count'] += 1


def controls():
    """Reject five incomplete variations on three- and four-person cases."""
    for fault, n, g, team in [
        ("parallel", 3, (3,5,6), (2,)),
        ("copy", 4, (3,5,10), (2,3)),
        ("direction", 4, (3,5,10), (2,3)),
        ("patch", 4, (3,5,10), (2,3)),
        ("internal", 4, (3,5,14), (0,3)),
    ]:
        verify(n, g, 11, Counter())
        try:
            verify(n, g, 11, Counter(), fault=fault)
        except AssertionError as error:
            expected = ("privacy", n, g, 11, team, 1, 0)
            require(error.args == (expected,), ("unexpected failure", fault, error.args))
        else:
            raise AssertionError(("missed control", fault))
    print("PASS. Detected all five missing safeguards.", flush=True)


def main():
    controls()
    for n,p in [(3,5),(4,7),(5,7),(6,11)]:
        stats = Counter()
        seen = {}
        for f in families(n,2):
            verify(n,f,p,stats,seen)
        require(stats["count"] == {3:19,4:135,5:1625,6:27191}[n], "coverage")
        print(n,p,stats,len(seen),"early reports",flush=True)
    rng = Random(191108)
    stats = Counter()
    for n in range(7,11):
        for t in range(400):
            g = [0]*rng.randint(2,n)
            for i in range(n):
                for j in rng.sample(range(len(g)),rng.choice([1,2,2,2])):
                    g[j] |= 1<<i
            verify(n,mins(q for q in g if q),13,stats)
        print("through",n,stats,flush=True)


if __name__ == "__main__":
    main()
