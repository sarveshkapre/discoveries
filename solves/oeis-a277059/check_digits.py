"""Direct multiplication in base n. No use of digit pairs or borrow counts."""


def formula(n):
    if n % 2 == 0:
        m = n // 2
        return (n**m - 1) // (n - 1) + m - 1
    m = (n + 1) // 4
    length = 2 * m if n % 4 == 1 else 2 * m - 2
    numerator = (n**length - 1) * (n**2 + 1)
    value, remainder = divmod(numerator, 2 * (n**2 - 1))
    assert remainder == 0
    return value + m + (n ** (2 * m - 1) if n % 4 == 3 else 0)


def covers(n, product):
    missing = set(range(1, n))
    while product and missing:
        product, digit = divmod(product, n)
        missing.discard(digit)
    return not missing


def repunit(n, length):
    return (n**length - 1) // (n - 1)


def main():
    # Source prefix for bases 2 through 13, OEIS A277059.
    prefix = (1, 4, 6, 14, 45, 370, 588, 3364, 11115, 168496, 271458, 2442138)
    assert tuple(map(formula, range(2, 14))) == prefix
    for n in range(2, 151):
        k = formula(n)
        for length in (n, n + 1, 2 * n + 3, 4 * n):
            assert covers(n, k * repunit(n, length)), (n, length)
        if n <= 12:
            unit = repunit(n, 2 * n + 3)
            for j in range(1, k):
                assert not covers(n, j * unit), (n, j)
    print("12 listed terms, 596 witness products, all smaller multipliers at one length through base 12")


if __name__ == "__main__":
    main()
