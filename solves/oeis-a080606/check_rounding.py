"""Independent forward generation and exact nearest-integer tests."""
from decimal import Decimal, localcontext
from pathlib import Path
import sys


def sequence(d, size):
    values = [0] + [d] * d  # Index zero is unused.
    i = 2
    while len(values) <= size:
        values.extend([d * i] * values[i])
        i += 1
    return values[:size + 1]


def nearest(x):
    # Decimal only guesses the nearest integer. Two independent integer
    # comparisons certify the choice, using tighter convergents than Lean.
    with localcontext() as ctx:
        ctx.prec = 50
        phi = (1 + Decimal(5).sqrt()) / 2
        value = phi ** (2 - phi) * Decimal(x) ** (phi - 1)
        r = int(value + Decimal("0.5"))
    for p, q, lower in [(987, 1597, True), (610, 987, False)]:
        while True:
            assert ((2*p + q)**2 < 5*q*q) == lower
            numerator = (2**q) * (q+p)**(q-p) * x**p
            boundary = (2*r + (-1 if lower else 1))**q * q**(q-p)
            if (numerator > boundary if lower else numerator < boundary):
                break
            p, q = p + q, p + 2*q
            assert q < 100000, (x, r)
    return r, value


def check(d, a, b, stop):
    values = sequence(d, stop)
    for n in range(1, stop + 1):
        r, estimate = nearest(d * n)
        if not -b <= values[n] - r <= a:
            assert n == stop
            print(f"d={d}, corrections [-{b},{a}], first failure n={n}, "
                  f"term={values[n]}, prediction={estimate:.10f}, nearest={r}")
            return
    raise AssertionError("missing counterexample")


if __name__ == "__main__":
    check(3, 1, 2, 10)
    for d, stop in enumerate([665, 155, 17, 26, 31, 43, 8], 2):
        check(d, d-1, d-1, stop)
    for d, size, path in zip((2, 3), (10000, 10062), sys.argv[1:]):
        rows = [tuple(map(int, s.split())) for s in Path(path).read_text().splitlines()
                if s.strip() and not s.lstrip().startswith('#')]
        assert rows == list(enumerate(sequence(d, size)[1:], 1))
        print("Matched", size, "published terms at spacing", d)
