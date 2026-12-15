"""Finite endpoint convention check. Separate from the cyclic theorem."""
from collections import Counter
from itertools import groupby
from random import Random
from check import advance


def word_step(n):
    """Retain leading zeros throughout a deletion, then take the integer value."""
    s = str(2 * n)
    while True:
        t = "".join(k for k, group in groupby(s) if len(list(group)) == 1)
        if s == t:
            return int(s or "0")
        s = t


def compare(starts):
    out = Counter()
    transitions = longest = 0
    for x in starts:
        depth = 0
        while x not in (0, 1, 5):
            nxt = word_step(x)
            assert nxt == advance(x)
            x = nxt
            depth += 1
            assert depth <= 2500
        out[x] += 1
        longest = max(longest, depth)
        transitions += depth
    print(f"{sum(out.values())} starts, {transitions} matching steps, maximum {longest}, "
          f"first arrivals at (0, 1, 5) = {(out[0], out[1], out[5])}")


if __name__ == "__main__":
    cores = [i for i in range(1, 99) if i % 11]
    compare(int(f"{x:02}" * n) for x in cores for n in (10, 30, 70, 170))
    rng = Random(323830)
    def mixed():
        for _ in range(4000):
            x = rng.choice(cores)
            y, z = rng.randrange(10000), rng.randrange(10000)
            yield int(str(y) + f"{x:02}" * 31 + f"{z:04}")
    compare(mixed())
