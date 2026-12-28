"""Compare exact minima to OEIS and test the construction without Catalan's identity."""
from hashlib import sha256


def fib_mod(n: int, m: int) -> int:
    """Binary doubling modulo m."""
    a, b = 0, 1
    for bit in bin(n)[2:]:
        c = a * (2 * b - a) % m
        d = (a * a + b * b) % m
        a, b = (c, d) if bit == "0" else (d, (c + d) % m)
    return a


def main() -> None:
    # Direct integer recurrence and exhaustive search of smaller candidates.
    fib = [0, 1]
    for _ in range(4 * 77):
        fib.append(fib[-1] + fib[-2])
    values = [
        next(k for k in range(1, 4 * n + 1) if (fib[n]**2 + fib[k]**2) % (k + n) == 0)
        for n in range(1, 78)
    ]
    # The concatenated %S, %T, %U fields of A248033, revision 8.
    digest = sha256(",".join(map(str, values)).encode("ascii")).hexdigest()
    assert digest == "f06af85ffbf271e0e488a5e71bce78b008085ae4979dd5552a7822fb58d0af6c"
    for n in range(1, 10001):
        m = 1
        while m <= n:
            m *= 5
        assert 0 < m - n <= 4 * n
        for _ in range(3):
            k = m - n
            assert (fib_mod(n, m)**2 + fib_mod(k, m)**2) % m == 0
            m *= 5
    print("Matched 77 minima and checked 30,000 constructed witnesses.")


if __name__ == "__main__":
    main()
