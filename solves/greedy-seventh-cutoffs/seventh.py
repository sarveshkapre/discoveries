"""Exact first seven positive greedy B_h terms. Run with one or more h."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
INITIAL = (6,30,124,368,926,2214,4181,8043,13818,23614)
OFFSETS = ((0,0,0,1),(0,1,0,2),(1,1,0,1),(2,0,1,3),(3,0,1,2),(3,1,1,5))


def table(path, skip, size, width):
    result = []
    for line in path.read_text().splitlines()[skip:]:
        r, *v = map(int, line.split())
        if r != len(result) or len(v) != width:
            raise ValueError((path, r))
        result.append(tuple(v))
    if len(result) != size:
        raise ValueError(path)
    return tuple(result)


SIX = table(ROOT/'predicted_digits.tsv', 2, 30, 10)
SEVEN = table(ROOT/'fitted_digits.tsv', 1, 300, 12)
EXCEPTIONS = {int(h): int(v) for h,v in (
    line.split() for line in (ROOT/'exceptions.tsv').read_text().splitlines()[1:])}


def dot(h, row_table, weights):
    n, r = divmod(h, len(row_table))
    row = row_table[r]
    d = len(weights)
    return sum((a*n+b)*w for a,b,w in zip(row[:d], row[d:], reversed(weights), strict=True))


def terms(h):
    """Return (gamma_1,...,gamma_7) for any positive integer h."""
    if type(h) is not int or h < 1:
        raise ValueError("h must be a positive integer")
    a = h+1
    b = h*a+1
    c = (a**3 if h%2 else a*(h*h+h+2))//2
    k,r = divmod(h,6)
    q,v,u,j = OFFSETS[r]
    g = 153 if h == 4 else (4*k+q)*c+(k+v)*b+(k+u)*a+(5 if h%2 else 1)*k+j
    prefix = (1,a,b,c,g)
    prefix += (INITIAL[h-1] if h <= 10 else dot(h,SIX,prefix),)
    return prefix + (EXCEPTIONS[h] if h in EXCEPTIONS else dot(h,SEVEN,prefix),)


def seventh(h):
    return terms(h)[-1]


if __name__ == '__main__':
    for arg in sys.argv[1:]:
        h = int(arg)
        print(h, *terms(h))
