"""Replay A295827 through n=8192 without using the claimed positive formula."""
from hashlib import sha256
from itertools import combinations
from math import comb

# SHA-256 of https://oeis.org/A295827/b295827.txt (2026-12-28).
TABLE = "caa55bee0608b993c032bf355a6dc6fd15b57ec6b32b2a85f780afda3dd9286d"


def least_odd_multiplier(d: int) -> int:
    """For an odd d > 1, search increasing dyadic product intervals."""
    w = d.bit_count()
    top = d.bit_length() - 1
    while True:
        # In [2**top, 2**(top+1)) the leading and trailing bits are set.
        low = max(3, ((1 << top) + d - 1) // d)
        first = low | 1
        last = ((2 << top) - 1) // d
        if comb(top - 1, w - 2) <= (last + 2 - first) // 2:
            best = None
            for places in combinations(range(1, top), w - 2):
                y = (1 << top) + 1 + sum(1 << i for i in places)
                if y > d and y % d == 0:
                    k = y // d
                    best = k if best is None else min(best, k)
            if best is not None:
                return best
        else:
            for k in range(first, last + 1, 2):
                if (d * k).bit_count() == w:
                    return k
        top += 1


def main() -> None:
    # Shifting both binary strings equally does not change their weights.
    # For odd part 1 the odd product would itself need weight one.
    odd = {1: -1}
    rows = []
    for n in range(1, 8193):
        d = n // (n & -n)
        if d not in odd:
            odd[d] = least_odd_multiplier(d)
        k = odd[d]
        if k > 0:
            assert k > 1 and k % 2 and (n * k).bit_count() == n.bit_count()
        rows.append(f"{n} {k}\n")
    assert sha256("".join(rows).encode("ascii")).hexdigest() == TABLE
    for e in range(1, 65):
        d = (1 << e) + 1
        assert least_odd_multiplier(d) == 4**e - 2**e + 1
    print("Matched 8192 table entries and the two-bit formula for e = 1..64.")


if __name__ == "__main__":
    main()
