"""One-sided decimal tails via first-digit constraints and a doubling graph.

Pass --rows to print the canonical list of (depth, denominator, numerator,
first failure). The value -1 records permanent survival. No input files
beyond classify.py and GridKernel.lean are needed.
"""
import sys
from collections import Counter
from hashlib import sha256
from math import gcd

from classify import reconstruct


def allowed_digits():
    # Keys (t,b) index the condition 2^t d != b mod 10 on a prepended digit d.
    return [[sum(1 << d for d in range(10) if d * (1 << t) % 10 != b)
             for b in range(10)] for t in range(38)]


def frontiers():
    masks = allowed_digits()
    roots = {(x.denominator, x.numerator) for x in reconstruct()}
    seen = set()
    now = roots
    levels = []
    while now:
        assert not (now & seen)
        seen.update(now)
        levels.append(now)
        nxt = set()
        for q, a in now:
            allowed = 1023
            for t in range(38):
                z, r = divmod(a << t, q)
                b = (10 * r // q - z) % 10
                allowed &= masks[t][b]
                if allowed == 0:
                    break
            while allowed:
                bit = allowed & -allowed
                d = bit.bit_length() - 1
                allowed -= bit
                num = d * q + a
                g = gcd(num, 10 * q)
                p = 10 * q // g, num // g
                if p in roots:
                    assert len(levels) == 1
                else:
                    assert p not in nxt
                    nxt.add(p)
        now = nxt
    return seen, levels


def advance(S):
    """The next round keeps x exactly when both x and {2x} belong to S."""
    kept = set()
    for q, a in S:
        c = 2 if q % 2 == 0 else 1
        if (q // c, (2 * a % q) // c) in S:
            kept.add((q, a))
    return kept


def main(dump):
    live, levels = frontiers()
    deadline = {}
    t = 37
    while True:
        new = advance(live)
        if live == new:
            break
        t += 1
        deadline.update({p: t for p in live - new})
        live = new
    depths = []
    digest = sha256()
    for k, layer in enumerate(levels):
        depths.append((k, len(layer), len(live & layer)))
        for q, a in sorted(layer):
            u = deadline.get((q, a), -1)
            s = f"{k},{q},{a},{u}\n"
            digest.update(s.encode("ascii"))
            if dump:
                sys.stdout.write(s)
    assert len(live) == 132578 and len(live) + len(deadline) == 206150
    assert t == 68 and deadline[(6451200, 106241)] == t
    assert max(k for k, _, n in depths if n) == 21 and len(depths) == 29
    if not dump:
        print("preperiod,through_37,permanent")
        for row in depths:
            print(*row, sep=",")
        print("Through 37:", len(live) + len(deadline), "Permanent:", len(live))
        print("First failures:", sorted(Counter(deadline.values()).items()))
        print("Last first failure:", t, "including 106241/6451200")
        print("SHA-256 of canonical rows:", digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertion checks must be enabled")
    main(sys.argv[1:] == ["--rows"])
