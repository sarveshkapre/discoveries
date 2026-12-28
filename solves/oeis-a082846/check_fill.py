"""Compare direct partial-sum anchors with independent edge substitution."""
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate


def direct(n):
    word = bytearray([0, 1, 2, 3])
    k, anchor = 3, 6
    for m in range(4, n + 1):
        if m == anchor:
            word.append(word[k])
            k += 1
            anchor += word[k]
        else:
            word.append(word[-1] % 3 + 1)
    return word[1:]


def substitute(n):
    # Edges in the order 31, 12, 23, 22, 13, 32, 33.
    rules = (b"0", b"13", b"204", b"25", b"126", b"01", b"012")
    target = bytes.maketrans(b"0123456", bytes([1, 2, 3, 2, 3, 2, 3]))
    word = bytearray([1, 2, 3])
    layer = b"012"
    while len(word) < n:
        word.extend(layer.translate(target))
        layer = b"".join(rules[i - 48] for i in layer)
    return word[:n]


def digest(values):
    return sha256(",".join(map(str, values)).encode("ascii")).hexdigest()


def polynomial(x):
    return x**5 - x**4 - x**3 - 2*x*x - x - 1


def check():
    word = direct(1_000_000)
    assert word == substitute(len(word))
    assert digest(word[:89]) == "4e340c4304f30cf181ac524f1612e05ad9826b73f2b468169a6b952a9fd9b010"
    assert digest(accumulate(word[:65])) == (
        "2525db2411e83786e56038a2d2c20f7b2d03850b1d52bf3acea1901bfb1403e5"
    )
    assert polynomial(Fraction("2.0943093717")) < 0 < polynomial(Fraction("2.0943093718"))
    print("Both source tables agree. Matching digits", len(word), "sum", sum(word))


if __name__ == "__main__":
    check()
