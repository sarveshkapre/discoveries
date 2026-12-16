"""Search for persistent decimal cores in the A323830 attractor conjecture."""

from collections import Counter
from itertools import groupby
from random import Random


def step(n):
    word = str(2 * n)
    while True:
        keep = []
        removed = False
        for digit, run in groupby(word):
            next(run)
            if next(run, None) is None:
                keep.append(digit)
            else:
                removed = True
        if not removed:
            return int(word)
        word = "".join(keep).lstrip("0") or "0"


def orbit(n, limit):
    seen = {}
    for i in range(limit):
        if n in (0, 1, 5):
            return i, 0, n
        if n in seen:
            return i, i - seen[n], n
        seen[n] = i
        n = step(n)
    return limit, None, n


def repeat_safe_cycles(length):
    mod = 10**length - 1
    good = bytearray(mod)
    for n in range(mod):
        word = str(n).zfill(length)
        good[n] = all(a != b for a, b in zip(word, word[1:] + word[0]))
    seen = bytearray(mod)
    cycles = []
    for start in range(1, mod):
        if seen[start]:
            continue
        n, count, safe = start, 0, True
        while not seen[n]:
            seen[n] = 1
            safe &= bool(good[n])
            count += 1
            n = (2 * n) % mod
        if safe:
            cycles.append((start, count))
    return cycles


def main():
    initial = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096,
               8192, 16384, 32768, 636, 1272, 25, 50, 1]
    assert all(step(a) == b for a, b in zip(initial, initial[1:]))

    for period in range(2, 6):
        cycles = repeat_safe_cycles(period)
        print(period, len(cycles), Counter(size for _, size in cycles), cycles[:5], flush=True)

    longest = ()
    for r in range(1, 99):
        if r % 11 == 0:
            continue
        for repeats in (10, 30, 70, 170):
            n = int(f"{r:02}" * repeats)
            depth, cycle, terminal = orbit(n, 2500)
            if cycle or cycle is None:
                print("persistent candidate", n, depth, cycle, terminal, flush=True)
                return
            longest = max(longest, (depth, r, repeats))
    print("Pure periodic seeds: all converge. Latest arrival", longest, flush=True)

    rng = Random(323830)
    for trial in range(4000):
        r = rng.choice([n for n in range(1, 99) if n % 11])
        prefix = rng.randrange(10000)
        suffix = rng.randrange(10000)
        repeats = 30
        n = int(f"{prefix}{r:02}" + f"{r:02}" * repeats + f"{suffix:04}")
        depth, cycle, terminal = orbit(n, 1200)
        if cycle or cycle is None:
            print("persistent candidate", n, depth, cycle, terminal, flush=True)
            return
        longest = max(longest, (depth, r, repeats))
    print("Boundary perturbations: all converge. Latest arrival", longest, flush=True)


if __name__ == "__main__":
    main()
