"""Exact rank tests for the three extra symbols in the middle theorem.

Participants are arrival positions. Group identifiers are bit masks.
Each dictionary is a linear form in three secret symbols (columns 0,1,2)
and independent random symbols. No Lean output is used.
"""
from collections import Counter
from itertools import combinations, chain, product
from finite import elts, rank, require, maximal_private
from pair import comb


def shapes(n):
    pairs = [sum(1 << i for i in edge) for edge in combinations(range(n), 2)]
    for vs in combinations(range(n), 3):
        t = sum(1 << i for i in vs)
        for a, b in combinations(pairs, 2):
            if a & t != a and b & t != b and not a & b & t:
                yield tuple(sorted((t, a, b)))


def maximal(n, groups):
    # Minimal hitting sets are exactly the minimal choices of one per group.
    covers = {sum(1 << i for i in set(xs)) for xs in product(*map(elts, groups))}
    for c in covers:
        if all(y == c or c & y != y for y in covers):
            yield elts((1 << n) - 1 - c)


def make(n, groups, p, stats, fault=None, reverse=False):
    secret = [{i: 1} for i in range(3)]

    def draw(i, j):
        return {3 + i*(n+5) + j: 1}

    def residual(x, terms):
        return comb(p, (1, x), *((-1, t) for t in terms))

    def plane(side, factor=1):
        out = []
        for t in (1, 2):
            terms = [comb(p, (factor, primary[i][t])) for i in side]
            if not weak and fault != 'ray':
                for i in side & active:
                    if i in opening:
                        pad = slots[i, next(iter(opening-{i}))]
                    elif i < clock:
                        pad = slots[i, clock]
                    else:
                        pad = extra[i][1]
                    terms.append(comb(p, (-i if t == 1 else 1, pad)))
            out.append(residual(secret[t], terms))
        return out

    primary, slots, extra = {}, {}, {}
    earlier, packets = [], []
    opening = set()
    active = set()
    clock = None
    for v in range(n):
        now = [set(elts(t)) for t in sorted(groups, reverse=reverse)
               if t.bit_length() == v+1]
        b = len(now)
        packet = []
        if b == 1 and not earlier and len(now[0]) == 2:
            opening = now[0]
        if len(earlier) + b >= 2 and clock is None:
            clock = v
        weak = clock == n-1 and len(earlier) == 1 and not opening
        if clock is None:
            require(v < n-1, "initial at final date")
            for j in range(n-1):
                if j != v:
                    share = j < v and {v, j} != opening
                    slots[v, j] = slots[j, v] if share else draw(v, j)
                    packet.append(slots[v, j])
        elif b < 2:
            extra[v] = [draw(v, n+3), draw(v, n+4)]
            packet.extend(extra[v])
        if b == 0:
            primary[v] = [draw(v, n+t) for t in range(3)]
            packet.extend(primary[v])
        elif b == 1:
            edge = now[0]
            side = edge - {v}
            fees = []
            if not earlier and len(edge) == 3 and fault != 'interior':
                fees.extend(slots[i, j] for i, j in combinations(sorted(edge), 2))
            for i in side:
                if (i in active and (i in opening or i in extra) and fault != 'tall'):
                    fees.append(extra[i][0] if i in extra else slots[i, clock])
                    stats['spare'] += 1
                else:
                    fees.append(primary[i][0])
            primary[v] = [residual(secret[0], fees), *plane(side)]
            packet.extend(primary[v])
        else:
            require(b == 2, "degree")
            left, right = (t - {v} for t in now)
            require(min(len(left), len(right)) == 1 and not left & right, "shape")
            scale = 2 if weak and left | right <= active and fault != 'double' else 1
            stats["twice" if scale == 2 else "plain"] += 1
            packet.extend(plane(left, scale))
            packet.extend(plane(right, scale))
            fees = []
            for i, j in product(left, right):
                if {i, j} == opening:
                    fees.append(comb(p, (-1 if fault != 'bridge' else 1, primary[i][0])))
                    stats['bridge'] += 1
                else:
                    fees.append(slots[i, j])
            packet.append(residual(secret[0], fees))
        earlier += now
        active.update(*now)
        ordinary = (2 + max(b, 1))*(n-4)
        require(len(packet) + ordinary <= 4*n-11, ("cost", n, groups, v))
        packets.append(packet)
    return packets


def test(n, g, prime, stats, prefixes=None, fault=None, reverse=False):
    packets = make(n, g, prime, stats, fault, reverse)
    if prefixes is not None:
        for v, packet in enumerate(packets[:-1]):
            report = v, tuple(t for t in g if t.bit_length() <= v+1)
            require(prefixes.setdefault(report, packet) == packet, ('prefix', report))
    for sets, expected in [(map(elts, g), 3), (maximal(n, g), 0)]:
        for I in sets:
            rows = list(chain.from_iterable(packets[i] for i in I))
            score = rank(rows, prime, 0) - rank(rows, prime, 3)
            mode = 'recovery' if expected else 'privacy'
            require(score == expected, (mode, prime, n, g, I, score))
            stats[mode] += 1
    stats['total'] += 1


def controls():
    for fault in ('double', 'bridge', 'interior', 'tall', 'ray'):
        try:
            for n, p in [(4, 5), (5, 5), (6, 7), (7, 7)]:
                for g in shapes(n):
                    test(n, g, p, Counter(), fault=fault)
        except AssertionError as err:
            require(err.args[0][0] in ('recovery', 'privacy'), err)
            print("Detected", fault, "fault", err, flush=True)
        else:
            raise AssertionError(("undetected fault", fault))


def main():
    controls()
    counts = (12, 180, 1140, 4725, 15120, 40572, 95760)
    for n, p in [(4, 5), (5, 5), (6, 7), (7, 7), (8, 11), (9, 11), (10, 11)]:
        stats, prefixes = Counter(), {}
        for g in shapes(n):
            if n <= 7:
                require(set(maximal(n, g)) == set(maximal_private(n, g)), ('maximal', g))
                test(n, g, p, Counter(), reverse=True)
            test(n, g, p, stats, prefixes)
        require(stats['total'] == counts[n-4], ('count', n, stats))
        print(n, p, stats, len(prefixes), "early reports", flush=True)


if __name__ == "__main__":
    main()
