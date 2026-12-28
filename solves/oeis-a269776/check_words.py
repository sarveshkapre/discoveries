"""Cross-check using literal words, labelled states and Hardin's b-file digest."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, count, product

TABLE = "d89f289ab5116aaa990436a27cb25bc69d593591721bd1d12d6f8a7131ebbb00"


def valid(word, allowed):
    repeats = [a for a, b in zip(word, word[1:]) if a == b]
    return all(b in allowed[a] for a, b in zip(repeats, repeats[1:]))


def labelled(allowed, length):
    alphabet = range(len(allowed))
    states = Counter((x, None) for x in alphabet)
    for _ in range(length):
        yield sum(states.values())
        new = Counter()
        for (x, last), weight in states.items():
            for y in alphabet:
                if x != y:
                    new[y, last] += weight
                elif last is None or y in allowed[last]:
                    new[y, y] += weight
        states = new


def cubic(k, d):
    a, b, c = (k + 1)**1, (k + 1)**2, (k + 1)**3
    while True:
        yield a
        a, b, c = b, c, 2*k*c - (k*k-d)*b - k*d*a


def relations(k, d):
    alphabet = set(range(k + 1))
    return product(*[[{x, *row} for row in combinations(sorted(alphabet - {x}), d-1)]
                     for x in sorted(alphabet)])


def test():
    tested = 0
    for k in range(1, 4):
        for d in range(1, k+2):
            for allowed in relations(k, d):
                tested += 1
                seq = cubic(k, d)
                values = list(labelled(allowed, 24))
                assert values == [next(seq) for _ in values]
                for n in range(1, 6):
                    words = product(range(k+1), repeat=n)
                    assert values[n-1] == sum(valid(w, allowed) for w in words)
                for n, (a, b, c, e, f) in enumerate(zip(
                        values, values[1:], values[2:], values[3:], values[4:])):
                    det = a*(c*f-e*e) - b*(b*f-e*c) + c*(b*e-c*c)
                    assert det == -(k+1)**3 * (k+1-d)**2 * (-k*d)**n
    digest = sha256()
    cols = []
    i = 0
    for k in count(1):
        cols.append(cubic(k, k))
        for column in reversed(cols):
            i += 1
            digest.update(f"{i} {next(column)}\n".encode("ascii"))
            if i == 9999:
                assert digest.hexdigest() == TABLE
                print(f"{tested} reflexive regular relations and {i} table entries passed.")
                return


if __name__ == "__main__":
    test()
