"""Order-eight exclusions for lifts with exactly one specified shared endpoint."""
import itertools
import sys
from collections import Counter
from math import comb, prod

def quartets(prime, shared_arm, separate_arm, third):
    """Return the interpolated cube coefficients in the basis A³,A²B,AB²,B³."""
    def nodes(pair):
        a, b = pair
        return [(3 - j) * a + j * b for j in range(4)]
    pivots = [x % prime for x in nodes(shared_arm) + nodes(separate_arm)]
    if len(set(pivots)) != 8:
        return None
    query = nodes(third)
    coefficients = []
    for s in pivots:
        others = [t for t in pivots if s != t]
        inv = pow(prod(s - t for t in others) % prime, -1, prime)
        coefficients.append([(-comb(3, j) * inv * prod(q - t for t in others)) % prime
                             for j, q in enumerate(query)])
    return coefficients


def pair_certificate(prime, first, middle, last):
    # first[0] and last[0] agree as integers, even if they lie outside 0..p-1.
    forms = quartets(prime, first, middle, last)
    if forms is None:
        return False
    quintics = []
    def coeff(a, b, k):
        return sum(a[j] * b[k-j] for j in range(max(0,k-3), min(3,k)+1))
    for i in (0, 4):
        a,b,c,d = forms[i:i+4]
        for l,r,u,v,k in ((b,b,a,c,3), (c,c,b,d,3), (b,c,a,d,9)):
            sextic = [(coeff(l,r,j) - k * coeff(u,v,j)) % prime for j in range(7)]
            assert sextic[0] == 0
            quintics.append(sextic[1:])  # remove B, using the exact shared endpoint
    # Binary quintics times binary quartics span degree nine iff the rank is ten.
    echelon = {}
    for form in quintics:
        for shift in range(5):
            row = [0]*shift + form + [0]*(4-shift)
            for j in range(10):
                if not row[j]:
                    continue
                if j not in echelon:
                    inv = pow(row[j], -1, prime)
                    echelon[j] = [v*inv % prime for v in row[j:]]
                    break
                scale = row[j]
                row[j:] = [(a-scale*b) % prime for a,b in zip(row[j:],echelon[j])]
    return len(echelon) == 10


def classify(prime):
    stats = Counter()
    for end in range(2, prime):
        first, last = (0, 1), (0, end)
        for middle in itertools.combinations([i for i in range(2, prime) if i != end], 2):
            if pair_certificate(prime, first, middle, last) or pair_certificate(prime, last, middle, first):
                stats["excluded"] += 1
            else:
                stats["inconclusive"] += 1
    print(f"p={prime}: excluded {stats['excluded']} of {sum(stats.values())} anchored shared-endpoint diagrams")


if __name__ == "__main__":
    for prime in map(int, sys.argv[1:]):
        classify(prime)
    print("Worked classes p=11, first=(0,1), middle=(2,3), last=(0,end)")
    for end in range(4,11):
        print(f"  end={end} excluded={pair_certificate(11,(0,1),(2,3),(0,end))}")
