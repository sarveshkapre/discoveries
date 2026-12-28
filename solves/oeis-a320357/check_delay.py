"""Generate terms with a divisor sieve and optionally compare the source table."""

from math import log
from pathlib import Path
import sys


def values(limit):
    tau = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for m in range(d, limit + 1, d):
            tau[m] += 1
    a = [1, 1]
    for n in range(2, limit + 1):
        a.append(a[-1] + a[n - tau[n]])
    return a


def main():
    a = values(9000)
    assert a[:12] == [1, 1, 2, 3, 4, 7, 9, 16, 20, 29, 38, 67]
    if len(sys.argv) == 2:
        lines = Path(sys.argv[1]).read_text().splitlines()
        table = [tuple(map(int, s.split())) for s in lines
                 if s.strip() and not s.startswith("#")]
        assert table == list(enumerate(a))
        print("Matched all 9,001 published terms.")
    print("n      log(a(n))/n     log10(a(n)/fit(n))")
    for n in (100, 500, 1000, 5000, 9000):
        ratio = (log(a[n]) - log(3.179662855437) - 0.3175 * n) / log(10)
        print(f"{n:4d}   {log(a[n]) / n:.8f}      {ratio:.4f}")


if __name__ == "__main__":
    main()
