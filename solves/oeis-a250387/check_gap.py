"""Cross-check A250387 using no external libraries."""

from collections import Counter
from hashlib import sha256
from itertools import accumulate, product
from pathlib import Path
from sys import argv


def literal(k, n):
    """Forward enumeration with the actual three-letter suffix."""
    alphabet = range(k + 1)
    counts = Counter(product(alphabet, repeat=3))
    following = {}
    for a, b, c in counts:
        following[a, b, c] = []
        for d in alphabet:
            _, low, high, _ = sorted((a, b, c, d))
            if low < high:
                following[a, b, c].append((b, c, d))
    for _ in range(n):
        new = Counter()
        for triple, count in counts.items():
            for target in following[triple]:
                new[target] += count
        counts = new
        yield sum(counts.values())


def unpack(k, vector):
    """Expand the seven coordinate lists, padding unused endpoints with zero."""
    it = iter(vector)
    inner = [[0] + [next(it) for _ in range(k-1)] + [0] for _ in range(4)]
    full = [[next(it) for _ in range(k)] for _ in range(3)]
    return (*inner, [0] + full[0], full[1] + [0], [0] + full[2])


def advance(k, vector):
    p, q, s, Q, t, P, A = unpack(k, vector)
    prefix = list(accumulate(P, initial=0))
    tails = [list(accumulate(reversed(w[1:]), initial=0))[::-1] for w in (Q, t)]
    high_Q, high_t = tails
    back_q = list(accumulate(reversed(q[:-1]), initial=0))
    back_Q = list(accumulate(reversed(Q[:-1]), initial=0))
    r = [(k-i)*P[i] + high_Q[i] for i in range(k)]
    f = [r[i] - i*Q[i] + high_t[k-i] - back_q[i] for i in range(k)]
    g = [0] + [i*p[k-i] + back_q[i-1] + (k-i)*s[i] + high_t[i] for i in range(1, k+1)]
    inner = range(1, k)
    positive = range(1, k+1)
    return ([f[i] - r[0] for i in inner]
            + [g[i] + r[0] for i in inner]
            + [f[i] - r[i] for i in inner]
            + [q[i] - r[0] for i in inner]
            + [g[i] + A[i] - p[k-i] for i in positive]
            + [p[i] + r[0] for i in range(k)]
            + [high_t[k-i] - (k-i)*prefix[i] - i*back_Q[k-i] for i in positive])


def column(k, n):
    if k == 0:
        yield from [0] * n
        return
    vector = ([0]*(k-1) + [k]*(k-1) + [0]*(2*k-2)
              + [k]*k + [1]*k + list(range(1, k+1)))
    for _ in range(n):
        p, q, s, _, t, P, A = unpack(k, vector)
        # Sum over increasing last pairs and one orientation of equal pairs.
        # The Q terms cancel between the three middle cases of the table.
        half = sum(y*A[y] + y*y*t[y] + y*(k-y)*q[y] + y*(y+1)//2*P[k-y]
                   + (k-y)*(y*s[y] + (k-y)*p[y]) for y in range(1, k+1))
        yield 2 * half
        vector = advance(k, vector)


def charpoly(k):
    """Newton identities applied to traces of powers, in descending order."""
    n = 7*k - 4
    vectors = [[int(i == j) for i in range(n)] for j in range(n)]
    coefficients = [1]
    traces = [0]
    for j in range(1, n+1):
        vectors = [advance(k, v) for v in vectors]
        traces.append(sum(v[i] for i, v in enumerate(vectors)))
        total = sum(traces[j-i]*c for i, c in enumerate(coefficients))
        assert total % j == 0
        coefficients.append(-total // j)
    return coefficients


def published_columns():
    # A250381 through A250386. Move all terms to the left, then hash
    # the full leading-first list of signed decimals separated by spaces.
    digests = [
        "a0304cdf48727c1c290533f6c79278f0634d589489604f41f1d119cf3c2a8b73",
        "1c06d3625eacf8ee2ef894a5af81538365c8e6b42c5b472c926718ee0d02da5e",
        "1e1b9c7cc2e0867463957059c3da69442ba619b8cad77b94f374c7b9f49b866f",
        "ba44dc7af3f08ea3822eda09272f5f1ff49e0d799c4865b72cf4508a7b7ef4d5",
        "d138aa137212a8e21205b04428cb01d9c19ac740ac826f594ae94e6187382f2a",
        "6fef794514a627a832b760fea29a3e1f55a9ccec5d00c46cbb70fff46cec7afc",
    ]
    for k, expected in enumerate(digests, 2):
        coefficients = charpoly(k)
        data = " ".join(map(str, coefficients))
        assert sha256(data.encode()).hexdigest() == expected, k
        print(f"k={k}  {data}")


def table():
    columns = {k: list(column(k, 142-k)) for k in range(1, 142)}
    lines = []
    for diagonal in range(1, 142):
        for n in range(1, diagonal + 1):
            k = diagonal + 1 - n
            lines.append(f"{len(lines)+1} {columns[k][n-1]}\n")
            if len(lines) == 9999:
                return "".join(lines)


def main():
    for k in range(1, 10):
        assert list(literal(k, 80)) == list(column(k, 80))
    print("720 literal counts agree.")
    for k in range(7):
        a, b, c = column(k, 3)
        assert a == k**4 + 2*k**3 + 2*k**2 + k
        assert 2*b == 2*k**5 + 3*k**4 + 4*k**3 + 3*k**2
        assert 30*c == 30*k**6 + 32*k**5 + 65*k**4 + 50*k**3 - 5*k**2 + 8*k
    published_columns()
    data = table()
    assert sha256(data.encode()).hexdigest() == (
        "396fe51432b78ab28876e0a1ee617f1f0a5cfef71be6e9d05957c5bbe912c045")
    if len(argv) > 1:
        assert data == Path(argv[1]).read_text()
    print("Three row identities, six characteristic polynomials and all 9999 entries agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    main()
