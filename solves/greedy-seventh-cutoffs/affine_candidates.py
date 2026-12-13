"""Build the affine weights used by the integer checks."""

from pathlib import Path


HERE = Path(__file__).resolve().parent


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def scale(k, x):
    return k*x[0], k*x[1]


def positive(x):
    return max(x, (0, 0))


def sixth_rows():
    path = HERE / 'predicted_digits.tsv'
    for line in path.read_text().splitlines()[2:]:
        r, *data = map(int, line.split())
        yield tuple(zip(data[:5], data[5:], strict=True))


def radix_rows(residue, rows):
    r, j = residue % 30, residue // 30
    k = r//6
    q, v, u, z = ((0,0,0,1),(0,1,0,2),(1,1,0,1),
                  (2,0,1,3),(3,0,1,2),(3,1,1,5))[r%6]
    m = (15, (r+1)//2)
    e = scale(-1, m) if r % 2 else add(m, (0,1))
    fifth = ((20,4*k+q),(5,k+v),(5,k+u),
             (25,5*k+z) if r%2 else (5,k+z))

    def translated(row):
        return tuple((10*d, d*j+c) for d, c in row)

    return (translated(rows[r]), translated(fifth), translated((m,m,e)),
            ((300,residue),(0,1)), ((300,residue+1),))
