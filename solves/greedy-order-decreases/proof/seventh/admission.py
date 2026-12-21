"""Admission checks for positions 4 through 7, all h >= 1."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formula import affine_rows, terms

START = 4


def possible(weights, x, p, m):
    """Can x be represented with positive budget p and negative budget m?"""
    if len(weights) == 1:
        return -m <= x <= p
    a,b = weights[-2:]
    lower = max(-m, -((p*a-x)//b))
    upper = min(p, (x+m*a)//b)
    return any(possible(weights[:-1], x-z*b, p-max(z,0), m+min(z,0))
               for z in range(lower, upper+1))


def forbidden(w, h, x):
    return any(possible(w, s*x, h, h-s) for s in range(1,min(h,h*w[-1]//x)+1))


def affine(pair):
    slope, offset = pair
    return offset + START * slope, slope


def dot(digits, weights):
    """Sum of affine digits times weights of degrees 0,1,... ."""
    assert len(digits) == len(weights)
    total = [0] * (len(weights) + 1)
    for (a, b), weight in zip(digits, weights, strict=True):
        for j, v in enumerate(weight):
            total[j] += a * v
            total[j+1] += b * v
    return total


def trim(interval, a, b):
    """Intersect an integer interval with a + b*t >= 0."""
    lo, hi = interval
    if b > 0:
        lo = max(lo, -(a // b))
    elif b < 0:
        bound = a // (-b)
        hi = bound if hi is None else min(hi, bound)
    elif a < 0:
        return None
    return None if hi is not None and hi < lo else (lo, hi)


def admissible(h, rows, digits, weights, copies):
    # A signed count is fixed at each level. All subset sums of the
    # already fixed counts must lie in [copies-h,h].
    def visit(rem, sums, interval):
        i = len(rem) - 1
        a, b = rem[i]
        if i == 0:
            carries = (0,)
        else:
            # After choosing z_i = rem_i + k, the remaining value is
            # R - k*w_i. It lies between -(h-s)*w_{i-1} and h*w_{i-1}.
            # A ratio of polynomials is a convex combination of the
            # coefficient ratios since every denominator coefficient is positive.
            residual = dot(rem[:i], weights[:i])
            pos = dot([(0, 0)]*(i-1) + [h], weights[:i])
            neg = dot([(0, 0)]*(i-1) + [(h[0]-copies, h[1])], weights[:i])
            triples = list(zip(residual, pos, neg, weights[i], strict=True))
            low = min(-((p-r)//w) for r,p,q,w in triples)
            high = max((r+q)//w for r,p,q,w in triples)
            carries = range(low, high+1)
        for k in carries:
            new = [(u+a+k, v+b) for u,v in sums]
            valid = interval
            for u, v in new:
                valid = trim(valid, h[0]-u, h[1]-v)
                if valid is None:
                    break
                valid = trim(valid, h[0]-copies+u, h[1]+v)
                if valid is None:
                    break
            if valid is None:
                continue
            if i == 0:
                raise AssertionError(('collision', h, copies, valid, sums+new))
            lower = [(x-k*p, y-k*q) for (x,y),(p,q) in
                     zip(rem[:i], rows[i], strict=True)]
            visit(lower, sums+new, valid)

    visit([(copies*a, copies*b) for a,b in digits], [(0,0)], (0,None))



def verify():
    for h in range(1,1200):
        w = terms(h)
        for k in range(4,8):
            x = w[k-1]
            assert x>w[k-2] and not forbidden(w[:k-1],h,x), (k,h)
    print("Finite admissibility passed at positions 4..7.")
    for r in range(300):
        h = affine((300, r))
        rows = [list(map(affine, row)) for row in affine_rows(r)]
        weights = [[1]]
        for i,digits in enumerate(rows[1:],1):
            if i>=3:
                assert all(a>=0 and b>=0 for a,b in digits)
                a,b = digits[-1]
                assert 3*a > h[0] and 3*b >= h[1] and a>1
                for s in (1,2):
                    admissible(h,rows[:i],digits,weights,s)
            weights.append(dot(digits,weights))
            assert min(weights[-1])>0
    print("Uniform admissibility passed at positions 4..7 on all 300 classes.")


if __name__ == "__main__":
    verify()
