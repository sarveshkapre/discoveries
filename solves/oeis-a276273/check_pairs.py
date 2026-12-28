"""Build from parity and parent minima, then compare to the double Gray expression."""
from hashlib import sha256

# https://oeis.org/A276273/b276273.txt — Jean-Marc Falcoz, accessed 2026-12-28.
TABLE = "fdfc15bccd506d0338eda553bd75b316e71099e6e9e4c9f78d79a754e9dba17f"


def gray(n: int) -> int:
    return n ^ (n >> 1)


def main() -> None:
    a = [1]
    for i in range(1, 200_000):
        required = (1, 0, 0, 1)[i % 4]
        candidate = a[i // 2]
        if candidate % 2 != required:
            candidate += 1
        a.append(candidate)
    assert all(v == gray(gray(i)).bit_count() + 1 for i, v in enumerate(a))
    mixed = [min(x, y) for x, y in zip(a, a[1:]) if (x + y) % 2]
    assert mixed == a[:len(a) // 2]
    assert set(a) == set(range(1, 19))
    rows = "".join(f"{n} {x}\n" for n, x in enumerate(a[:10004], start=1))
    assert sha256(rows.encode("ascii")).hexdigest() == TABLE
    print("Matched 10,004 table rows, 200,000 formulas and 100,000 mixed pairs.")


if __name__ == "__main__":
    main()
