"""Direct ordinal rows versus independent coefficient and address tests."""
from collections import Counter
from hashlib import sha256


def ordinal(row):
    counts = Counter()
    out = []
    for x in row:
        counts[x] += 1
        out.append(counts[x])
    return out


def powers_of_x(limit):
    """Support of [0; X, X^2, X^4, ...] over F2 in t = 1/X.

    Solve F + t F(t^2) F = t coefficient by coefficient. Once exponent k
    enters F, add 2k+1 to the reciprocal denominator and account for every
    new ordered pair, including the diagonal exactly once.
    """
    pending = bytearray(limit + 1)
    pending[1] = 1
    exponents = []
    for k in range(1, limit + 1):
        if pending[k]:
            for j in exponents:
                if 2*j + k + 1 <= limit:
                    pending[2*j + k + 1] ^= 1
                if 2*k + j + 1 <= limit:
                    pending[2*k + j + 1] ^= 1
            if 3*k + 1 <= limit:
                pending[3*k + 1] ^= 1
            exponents.append(k)
    return exponents


def ones(limit):
    pending = [2]
    result = {1}
    while pending:
        p = pending.pop()
        if p <= limit:
            result.add(p)
            pending.extend((2*p - 1, 4*p))
    return result


def main():
    a = [1]
    f, g = 1, 1
    for _ in range(16):
        row = ordinal(a)
        assert set(row) == set(range(1, g + 1))
        a.extend(row)
        f, g = g, f + g
    values = ",".join(map(str, a[:8192])).encode("ascii")
    assert sha256(values).hexdigest() == (
        "508a64d9e5e7dc5f6270097d818425a0cf722c21f5c0873973992b3c5a066b92"
    )
    assert {j for j, x in enumerate(a, 1) if x == 1} == ones(len(a))
    first = {}
    for j, x in enumerate(a, 1):
        first.setdefault(x, j)
    assert list(first) == list(range(1, f + 1))
    assert list(first.values()) == powers_of_x(len(a))
    assert first[1] == 1 and first[3] == 7
    for n in range(17):
        p = 2**n - n % 2
        assert a[p - 1] == max(a[:2**n])
    print(f"{len(a)} entries, {len(first)} exact first positions, 8192 OEIS values matched")


if __name__ == "__main__":
    main()
