"""Enumerate balanced binary integers in numerical order and parse at first returns."""

from hashlib import sha256
from math import comb
from pathlib import Path
from sys import argv


def words(n):
    if n == 0:
        yield ""
        return
    for value in range(1 << (2*n-1), 1 << (2*n)):
        digits = bin(value)[2:]
        if digits.count("1") != n:
            continue
        balance = 0
        for digit in digits:
            balance += 1 if digit == "1" else -1
            if balance < 0:
                break
        else:
            yield digits


def parse(word):
    if not word:
        return 0, 0, 0
    balance = 0
    for i, digit in enumerate(word):
        balance += 1 if digit == "1" else -1
        if balance == 0:
            l, a, hl = parse(word[1:i])
            r, b, hr = parse(word[i+1:])
            reflected = 1 + (r + (r+l)**2 + 3*l)//2
            ordinary = 1 + (a + (a+b)**2 + 3*b)//2
            return reflected, ordinary, 1 + max(hl, hr)
    raise ValueError("Missing first return")


def main():
    tower = [0]
    for _ in range(9):
        x = tower[-1]
        tower.append(1 + x*(x+1)//2)
    rows = []
    for n in range(9):
        block = [parse(word) for word in words(n)]
        assert len(block) == comb(2*n, n)//(n+1)
        assert block[0][:2] == (tower[n], tower[n+1]-1)
        assert block[-1][:2] == (tower[n+1]-1, tower[n])
        for r, a, height in block:
            assert tower[height] <= min(r, a) <= max(r, a) < tower[n+1]
        rows.extend(block)
    assert len(rows) == 2056
    hashes = [
        ("071651", "1b795ca28848e3b87609414e110ba80d60a21a37aa89666e8a373b704c81ffc6"),
        ("071653", "1894007de586b9ef0593f97cd3b7b380f1cc86646aa17d205c1ab8d8c2a761c9"),
    ]
    for j, (number, expected) in enumerate(hashes):
        text = "".join(f"{i} {row[j]}\n" for i, row in enumerate(rows))
        assert sha256(text.encode()).hexdigest() == expected
        if len(argv) > 1:
            assert text == (Path(argv[1]) / f"b{number}.txt").read_text()
        print(f"A{number} agrees at all {len(rows)} positions.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    main()
