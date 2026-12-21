"""Read the typeset tables directly. Usage: python3 -I -B formula.py 91 92 245 246"""
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Enable Python assertions for the mathematical checks.")

E = {1, 5, 11, 15, 21}
FIFTH = ((0,0,0,1), (0,1,0,2), (1,1,0,1), (2,0,1,3), (3,0,1,2), (3,1,1,5))
SIXTH = (6,30,124,368,926,2214,4181,8043,13818,23614)
PAPER = Path(__file__).resolve().parents[1] / "decreases.tex"


def cell(s):
    s = s.strip().removeprefix(r"\(").removesuffix(r"\)").replace(r"\,", "")
    if not s:
        return ()
    return tuple(map(int, s.split(",")))


def load(tex):
    """Fail if a row or a digit is omitted, repeated, or assigned to the wrong type."""
    tables = {}
    for block in tex.split(r"\begin{table}")[1:]:
        block = block.split(r"\end{table}", 1)[0]
        name = re.search(r"\\label\{([a-z]+)\}", block)[1]
        if name not in ("slopes", "corrections", "exceptions"):
            continue
        assert name not in tables
        data = block.split(r"\hline")[2]
        tables[name] = [
            [cell(c) for c in line.strip().removesuffix(r"\\").split("&")]
            for line in data.splitlines() if "&" in line]
    a, b, exc = {}, {}, {}
    for ids, u, v in tables["slopes"]:
        assert len(u) == 5 and len(v) == 6
        for r in ids:
            assert r not in a
            a[r] = (u, v)
    for (r,), row, *cs in tables["corrections"]:
        p = 2 if r in E else 5
        assert len(row) == 5 and len(cs) == 5 and r not in b
        assert all(len(x) == 6 for x in cs[:p]) and not any(cs[p:])
        b[r] = row, cs[:p]
    assert set(a) == set(b) == set(range(30))
    for line in tables["exceptions"]:
        assert len(line) == 6
        for (h,), (y,) in zip(line[::2], line[1::2], strict=True):
            assert h not in exc
            exc[h] = y
    assert len(exc) == 42 and max(exc) == 91 and set(range(1, 11)) <= exc.keys()
    return a, b, exc


SLOPES, ADDS, EXCEPTIONS = load(PAPER.read_text(encoding="ascii"))


def digits(h):
    """Canonical digit candidates from 2 through 7, units first within each row."""
    a, r = divmod(h, 30)
    t, ell = divmod(h, 6)
    m = (h+1)//2
    q, v, u, z = FIFTH[ell]
    s6, s7 = SLOPES[r]
    b, c = ADDS[r]
    j = a % (2 if r in E else 5)

    def combine(slopes, d, adds):
        return tuple(h*x//d+y for x, y in zip(reversed(slopes), reversed(adds), strict=True))

    return ((h+1,), (1,h), (m+1-h%2, m-h%2, m),
            ((5 if h%2 else 1)*t+z,t+u,t+v,4*t+q),
            combine(s6,30,b), combine(s7,300,c[j]))


def affine_rows(r):
    """(slope, intercept) in n on h=300*n+r. All floors then have integral slopes."""
    assert 0 <= r < 300
    return [()] + [tuple((y-x, x) for x,y in zip(u,v,strict=True))
                   for u,v in zip(digits(r), digits(r+300),strict=True)]


def dot(row, w):
    return sum(x*y for x,y in zip(row, w, strict=True))


def continuation(h):
    w = [1]
    for row in digits(h):
        w.append(dot(row, w))
    return w


def terms(h):
    if not isinstance(h, int) or h < 1:
        raise ValueError("Expected a positive order.")
    w = continuation(h)
    assert w[3] == ((h+1)**3 if h%2 else (h+1)*(h*h+h+2))//2
    if h == 4:
        w[4] = 153
    if h <= 10:
        w[5] = SIXTH[h-1]
    if h in EXCEPTIONS:
        w[6] = EXCEPTIONS[h]
    return tuple(w)


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        print(arg, *terms(int(arg)))
