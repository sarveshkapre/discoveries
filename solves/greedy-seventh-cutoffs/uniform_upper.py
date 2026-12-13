"""Check every seventh-term candidate on n >= 4 by exact polynomial bounds.

All coefficients are in ascending order in t = n - 4. No floating point,
guessed carry range, or asymptotic comparison is used.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_affine_cover import canonical_rows, read_data, sixth_rows

START = 4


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
    source = tuple(sixth_rows())
    data = dict(read_data(Path(__file__).with_name('fitted_digits.tsv')))
    assert set(data) == set(range(300))
    for r in range(300):
        h = affine((300, r))
        rows = [list(map(affine, row)) for row in canonical_rows(r, source)]
        weights = [[1]]
        for row in rows[1:]:
            weight = dot(row, weights)
            assert all(c > 0 for c in weight)
            weights.append(weight)
        digits = list(map(affine, data[r]))
        assert all(a >= 0 and b >= 0 for a,b in digits)
        a, b = digits[-1]
        assert 3*a > h[0] and 3*b >= h[1] and a > 1
        for s in (1,2):
            admissible(h, rows, digits, weights, s)
    print('All 300 upper bounds verified for h >= 1200.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    verify()
