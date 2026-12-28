"""Checks for SingleFive.md. Standard library only. Run with python3 -B."""
from collections import Counter
from itertools import product


def first(q):
    return 9*q*q + 20*q + 16


def step(q, gap):
    m = 9*q + 4
    p = gap % 3
    assert p in (0, 1)
    num = m*(gap - 2 - p) + 17 + 3*p
    assert num % 3 == 0
    return num // 3


def phases(q, n):
    gap = first(q)
    bits = []
    for _ in range(n):
        p = gap % 3
        bits.append(p)
        if p == 2:
            break
        gap = step(q, gap)
    return tuple(bits)


def direct(q, budget):
    """Every trial uses the original expression, with no gap compression."""
    assert q >= 4
    m = 9*q + 4
    r = 3*q + 9
    x = 2*m + 12 + r
    y = 3*m + 15 + r
    e = 4*m + 14
    u = x + m*(r-1) + 1
    v = y + m*(r-2) + 5
    gap = first(q)
    last = 36*q*q + 125*q + 90
    assert v == u+7 and last == v+5+gap
    assert gap > 2*m and last <= 5*gap and last+64 <= budget
    # At each large gap check endpoint, gap, preceding two gaps, mark
    # made by this choice, and largest earlier mark if still pending.
    events = [(x, r, 1, 1, -3, 3*m+11), (y, r, 2, 1, 4, u),
              (last, gap, 1, 1, e, None)]
    index = 18*q*q + 66*q + 37
    indices = [index]
    bits = []
    while True:
        p = gap % 3
        far = last + m*(gap-1) + 1
        if p == 2:
            end = min(budget, far+1000)
            if end >= far:
                bits.append(2)
            break
        new = step(q, gap)
        nxt = far + 5 - p + new
        if nxt+64 > budget:
            end = last+64
            break
        assert 4*new > m*gap and nxt <= 5*new
        events.append((nxt, new, 1, 1, last-3, None))
        index += 2*new + (2*m-20 + (2*m-8)*p)//3
        indices.append(index)
        bits.append(p)
        gap, last = new, nxt

    # 1 means chosen, 2 marked. A hole can be marked more than once.
    flags = bytearray(end+1)
    flags[:4] = bytes([1])*4
    a, b, c, d = 0, 1, 2, 3
    term_index = 3
    actual_indices = []
    peak = -1
    actual = []
    alternating = 1
    while d < end:
        trial = d+1
        base = (m-4)*a + (4-m)*b - m*c + (m+4)*d
        while trial <= end:
            mark = base - 3*trial
            if (not flags[trial] and mark != trial and
                    (mark < 0 or mark > d or not flags[mark] & 1)):
                break
            trial += 1
        if trial > end:
            break
        term_index += 1
        if trial-d > 5:
            actual_indices.append(term_index)
            actual.append((trial, trial-d, c-b, d-c, mark,
                           peak if peak > trial else None))
        if d >= last:
            assert trial-d == alternating, (q, d, trial, alternating)
            alternating = 3-alternating
        flags[trial] = 1
        if 0 <= mark <= end:
            flags[mark] |= 2
        peak = max(peak, mark)
        a, b, c, d = b, c, d, trial
    assert actual == events, (q, actual, events)
    assert actual_indices[2:] == indices, (q, actual_indices[2:], indices)

    def regular(origin, stop):
        for z in range(origin, stop):
            assert bool(flags[z] & 1) == ((z-origin) % 3 != 2), (q, z)

    regular(6, 2*m+7)
    regular(x, 3*m+11)
    regular(y, e)
    regular(e+3, v)
    for old, new in zip(events[2:], events[3:]):
        regular(old[0], old[0]+m*(old[1]-1)+1)
    regular(last, end+1)
    return end, tuple(bits)


def lift(bits):
    """Construct the parameter for a binary word and a final 2."""
    q = 0
    power = 1
    target = tuple(bits)+(2,)
    for j in range(len(target)):
        choices = [q+h*power for h in range(3)
                   if phases(q+h*power, j+1) == target[:j+1]]
        assert len(choices) == 1
        q = choices[0]
        power *= 3
    q += power
    assert power <= q < 2*power and phases(q, len(target)) == target
    return q


if __name__ == "__main__":
    total = 0
    counts = Counter()
    tests = list(range(4, 25))+[100, 101, 102]
    for q in tests:
        end, bits = direct(q, 1500000)
        total += end-3
        counts.update(bits)
        print("q", q, "through", end, "full returns or tail crossings", bits)
    assert min(counts[p] for p in (0, 1, 2)) > 0
    print("Direct trials", total, "phase counts", sorted(counts.items()))

    n = 11
    words = Counter(phases(q, n) for q in range(4, 4+3**n))
    for j in range(n):
        for w in product((0, 1), repeat=j):
            assert words[w+(2,)] == 3**(n-j-1)
    for w in product((0, 1), repeat=n):
        assert words[w] == 1
    print("All", 3**n, "parameter classes tested through", n, "stages")

    for bits in ((0,)*100, (1,)*100, (0, 1)*50):
        q = lift(bits)
        g = first(q)
        for _ in bits:
            g = step(q, g)
        print("Lift", bits[:4], "length", len(bits), "q", q,
              "last gap bit length", g.bit_length())
