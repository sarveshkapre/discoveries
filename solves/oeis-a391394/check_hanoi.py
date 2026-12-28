"""Compute ranks by legal moves, independently of the finite-set recursion."""

from hashlib import sha256
from math import isqrt


def play(disks):
    stacks = [(1 << disks) - 1, 0, 0]
    peg = [0] * disks
    seen = [{0}, {0}]
    for t in range(1, 1 << disks):
        bit = t & -t
        d = bit.bit_length() - 1
        start = peg[d]
        end = (start + (-1 if d % 2 else 1)) % 3
        assert stacks[start] & bit
        assert (stacks[start] | stacks[end]) & (bit - 1) == 0
        peg[d] = end
        stacks[start] ^= bit
        stacks[end] |= bit
        seen[0].add(stacks[1])
        seen[1].add(stacks[2])
    assert stacks[1 if disks % 2 else 2] == (1 << disks) - 1
    return tuple(map(sorted, seen))


def proposal(n):
    return (2*n - 1 + isqrt(20*n*n)) // 4


def correct(n):
    if n <= 2:
        return n
    r = n - 2
    return 3 + (r + isqrt(5*r*r)) // 2


def hilbert(i, j, order):
    index = 0
    for k in reversed(range(order)):
        half = 1 << k
        x, y = int(i >= half), int(j >= half)
        index = 4*index + ((3*x) ^ y)
        i %= half
        j %= half
        if y == 0:
            if x:
                i, j = half-1-i, half-1-j
            i, j = j, i
    return index


def check():
    second, third = play(20)
    assert third[:14] == [0, 2, 3, 8, 9, 12, 14, 15, 32, 33, 36, 38, 39, 48]
    assert [hilbert(0, j, 13) for j in range(8)] == [0, 1, 14, 15, 16, 19, 20, 21]
    fixed = [j for j in range(8192) if hilbert(0, j, 13) == int(bin(j)[2:], 4)]
    assert fixed == second[:610]
    # A165404 table indexed 0 through 609, stripped and with one final newline.
    data = "".join(f"{i} {x}\n" for i, x in enumerate(fixed))
    assert sha256(data.encode()).hexdigest() == (
        "52d6c8bd8a89f7a169f6aba6d74073c6958a307c3754b981c92ffe13039dcc00"
    )
    ranks = {x: j for j, x in enumerate(third, 1)}
    failures = []
    for n, x in enumerate(second, 1):
        assert ranks[2*x] == correct(n)
        if proposal(n) != correct(n):
            failures.append(n)
    assert failures[0] == 36
    assert (proposal(36), third[56], second[35], third[57]) == (57, 513, 258, 516)
    print(len(second), "ranks checked,", len(failures), "failures of the proposal")
    print("First failures", failures[:8])


if __name__ == "__main__":
    check()
