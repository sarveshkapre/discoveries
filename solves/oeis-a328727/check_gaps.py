"""Direct digit scan, independent of the block decomposition."""
from hashlib import sha256

DIGEST = "4e71ef9c8e7af66b606b33371ddddf79d32dd82c48e9436e148e4129f73ade78"


def valid(x: int, b: int) -> bool:
    last = 0
    while x:
        x, digit = divmod(x, b)
        if last and digit:
            return False
        last = digit
    return True


def label(y: int, b: int) -> int:
    k = 0
    while y % b == 0:
        k += 1
        y //= b
    return k + int(y % b > 1)


def gap(n: int, b: int) -> int:
    delta, r = divmod(b**n + (1 if n % 2 else b), b + 1)
    assert r == 0
    return delta


def main() -> None:
    checked = 0
    for b in range(2, 13):
        end = 3**13 if b == 3 else 100_000
        xs = [x for x in range(end) if valid(x, b)]
        for x, y in zip(xs, xs[1:]):
            assert y - x == gap(label(y, b), b), (b, x, y)
            checked += 1
        n = 0
        while b**n < end:
            i = xs.index(b**n)
            assert xs[i] - xs[i - 1] == gap(n, b)
            n += 1
        if b == 3:
            rows = "".join(f"{i} {x}\n" for i, x in enumerate(xs, 1))
            assert len(xs) == 10_923
            assert sha256(rows.encode("ascii")).hexdigest() == DIGEST
    print(f"Checked {checked:,} gaps in bases 2..12 and matched all 10,923 A328727 rows.")


if __name__ == "__main__":
    main()
