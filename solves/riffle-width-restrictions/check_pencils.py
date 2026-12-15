"""Exact two-dimensional decoder tests. Standard-library Python, no inputs."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, lcm, prod


def walsh(values):
    a = list(values)
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2 * step):
            for i in range(start, start + step):
                x, y = a[i], a[i + step]
                a[i], a[i + step] = x + y, x - y
        step *= 2
    return a


def slope(x, y):
    g = gcd(x, y)
    if g == 0:
        return None
    sign = 1 if x > 0 or (x == 0 and y > 0) else -1
    return sign * x // g, sign * y // g


def slopes(first, second):
    counts = Counter(slope(x, y) for x, y in zip(first, second))
    counts.pop(None, None)
    return counts


def capacity(counts, target):
    r = sum(counts.values())
    m = counts[target]
    largest_other = max((v for u, v in counts.items() if u != target), default=0)
    return min((r + m) // 2, r - largest_other)


def obstruction(x, y, read_x, read_y):
    counts = slopes(read_x, read_y)
    for b, (u, v) in enumerate(zip(x, y)):
        target = slope(u, v)
        if target is not None and capacity(counts, target) < len(x):
            return b, sum(counts.values()), counts[target], capacity(counts, target)
    return None


def direct_reads(x, spectra):
    n = len(x)
    return [sum(x[a] * seed[a ^ t] for a in range(n))
            for profile in spectra for seed in [walsh(profile)] for t in range(n)]


def make_word(input_spectrum, spectra, direct=False):
    x = walsh(input_spectrum)
    reads = [len(x)*v for profile in spectra for v in
             walsh([a*b for a, b in zip(input_spectrum, profile)])]
    if direct:
        assert reads == direct_reads(x, spectra)
    return x, reads


def small_pencil_checks():
    @lru_cache(maxsize=None)
    def matching(counts):
        choices = [i for i, v in enumerate(counts) if v]
        if len(choices) < 2:
            return 0
        best = 0
        for i, j in combinations(choices, 2):
            remaining = list(counts)
            remaining[i] -= 1
            remaining[j] -= 1
            best = max(best, 1 + matching(tuple(remaining)))
        return best
    tested = 0
    for counts in product(range(4), repeat=5):
        expect = counts[0] + matching(counts[1:])
        assert expect == capacity(Counter(dict(enumerate(counts))), 0)
        tested += 1
    print(f"{tested} pencil multiplicity patterns agree with exhaustive disjoint matching.")
    # Known four-symbol decoder, with two copies of one seed and four constant columns.
    seeds = [[2, -1, -1, -1]] * 2 + [[1, 1, 1, 1]]
    words = []
    for x in product([-1, 0, 1], repeat=4):
        reads = [sum(x[i] * seed[i ^ t] for i in range(4)) for seed in seeds for t in range(4)]
        words.append((x, reads))
    for (x, u), (y, v) in combinations(words, 2):
        assert obstruction(x, y, u, v) is None
    print(f"n=4: positive control passed all {len(words)*(len(words)-1)//2} input pairs.")


def moment_test(c0, coefficients, common, direct=False):
    n = 32
    labels = [c0 + sum(c * (-1 if s >> i & 1 else 1) for i, c in enumerate(coefficients))
              for s in range(n)]
    profiles = [[v * w**p for v, w in zip(common, labels)] for p in range(3)]
    # These values are independent of the clean labels. Every witness below vanishes there.
    profiles[0][0], profiles[1][0], profiles[2][0] = common[0], 1000003, 9000007
    scale = lcm(*common)
    words = [make_word([scale // a if s >> j & 1 else 0 for s, a in enumerate(common)],
                       profiles, direct) for j in range(5)]
    for x, u in words:
        if sum(v != 0 for v in u) < n:
            return "support", None
    if len(set(coefficients)) == 1:
        plane = [s for s in range(n) if (s & 3) in (1, 2) and
                 ((s >> 2) & 3) in (1, 2) and s < 16]
        assert len(plane) == 4 and len({labels[s] for s in plane}) == 1
        x, u = make_word([scale // a if s in plane else 0 for s, a in enumerate(common)],
                         profiles, direct)
        assert any(x) and sum(v != 0 for v in u) < n
        return "plane", None
    j, k = next((j, k) for j, k in combinations(range(5), 2) if coefficients[j] != coefficients[k])
    x, u = words[j]
    y, v = words[k]
    assert sum(s*t for s, t in zip(x, y)) > 0
    b = next(i for i in range(n) if x[i] and y[i])
    counts = slopes(u, v)
    target = slope(x[b], y[b])
    assert capacity(counts, target) < n
    if direct:
        assert all(all(v > 0 for v in walsh(profile)) for profile in profiles)
        assert len(set(labels)) == 32
        # Normalized second seed before B, up to an irrelevant common factor.
        normalized = [prod(common)*v//a for v, a in zip(profiles[1], common)]
        t = walsh(normalized)
        assert len({t[31 ^ i] for i in (0, 1, 2, 4, 8, 16)}) == 1
    return "pencil", (sum(bool(z) for z in u), sum(bool(z) for z in v),
                      sum(counts.values()), counts[target], capacity(counts, target))


def moment_checks():
    sample = moment_test(40, [1, 2, 4, 8, 16], [33]+[1]*31, direct=True)
    print("n=32: dense one-error moment example, (live x, live y, union, aligned, capacity)",
          sample[1])
    counts = Counter()
    common = [2 + ((i*i + 3*i) % 7) for i in range(32)]
    for c in combinations_with_replacement(range(-2, 3), 5):
        for c0 in range(-2, 3):
            reason, _ = moment_test(c0, c, common)
            counts[reason] += 1
    print("n=32: signed coefficient controls", dict(sorted(counts.items())))


def packet_checks():
    sizes = [2, 4, 4]
    def digit(s, j):
        return (s // prod(sizes[:j])) % sizes[j]
    factors = [[[1 + (2 + v)**(1 + j + p) for v in range(m)] for p, m in enumerate(sizes)]
               for j in range(3)]
    profiles = [[prod(factors[j][p][digit(s, p)] for p in range(3)) for s in range(32)]
                for j in range(3)]
    # Pick the common factor so that the first partition input is a point mass.
    part = [prod(factors[p][p][digit(s,p)] for p in range(3)) for s in range(32)]
    scale = lcm(*part)
    common = [scale // a for a in part]
    profiles = [[a*v for a, v in zip(common, profile)] for profile in profiles]
    words = []
    for assignment in permutations(range(3)):
        denoms = [common[s]*prod(factors[j][p][digit(s,p)] for p,j in enumerate(assignment))
                  for s in range(32)]
        scale = lcm(*denoms)
        x, u = make_word([scale // a for a in denoms], profiles, direct=True)
        assert sum(bool(v) for v in u) == 32
        words.append((x,u))
    assert sum(bool(v) for v in words[0][0]) == 1
    seen = None
    for x, u in words:
        for h in range(1, 32):
            y = [x[i ^ h] for i in range(32)]
            v = [u[32*j + (t ^ h)] for j in range(3) for t in range(32)]
            seen = obstruction(x, y, u, v)
            if seen:
                break
        if seen:
            break
    assert seen
    print("n=32: all six packet inputs have 32 live reads; rejecting translated pair",
          "(target, union, aligned, capacity)", seen)


if __name__ == "__main__":
    small_pencil_checks()
    moment_checks()
    packet_checks()
