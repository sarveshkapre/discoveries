"""Independent exact binomial search. Requires only Python 3.9 or later."""

from collections import defaultdict, deque
from functools import cache
from hashlib import sha256
from math import comb

WORD = "1100120013213101030203212331000230002312012010002103322012212"
VALUE = 1669362045421948007169401533036994982
RANK = 197326667237445787348230920048687417


@cache
def size(length, count):
    if 0 <= count <= length:
        return comb(length, count) * 3**(length-count)
    return 0


def label_rank(word, label):
    count = word.count(str(label))
    need = count
    total = 0
    for i, digit in enumerate(map(int, word)):
        remaining = len(word) - i - 1
        total += sum(size(remaining, need - (v == label)) for v in range(digit))
        need -= digit == label
    return count, total


@cache
def first(length, ones, twos, gap):
    """Least suffix closing both counts and the difference in starting ranks."""
    a, b = size(length, ones), size(length, twos)
    if not a or not b or gap >= b or gap <= -a:
        return None
    if length == 0:
        return ""
    for digit in range(4):
        left = ones - (digit == 1)
        right = twos - (digit == 2)
        suffix = first(length-1, left, right, gap)
        if suffix is not None:
            return str(digit) + suffix
        gap += size(length-1, left) - size(length-1, right)
    return None


def check_table():
    buckets = defaultdict(deque)
    for n in range(4096):
        word = format(n, "012b")
        pairs = [word[i:i+2] for i in range(0, 12, 2)]
        buckets[pairs.count("10")].append(n)
    lines = []
    for n in range(4096):
        ones = sum((n >> (2*i)) & 3 == 1 for i in range(6))
        lines.append(f"{n} {buckets[ones].popleft()}\n")
    assert sha256("".join(lines).encode()).hexdigest() == (
        "b081172770fef69020dd474f9c2157ed0aa42abe7322d17b2eaeaef56c1cd1e4"
    )


def check():
    check_table()
    assert int(WORD, 4) == VALUE
    assert label_rank(WORD, 1) == label_rank(WORD, 2) == (15, RANK)
    # Leading zeros do not change either count. One width covers all smaller inputs.
    candidates = (first(61, k, k, 0) for k in range(1, 31))
    assert min(x for x in candidates if x is not None) == WORD
    for m in (61, 62, 100, 240):
        word = "3" + WORD.rjust(m, "0")
        assert label_rank(word, 1) == label_rank(word, 2)
    print("All 4096 source values agree. First exceptional fixed point", VALUE)
    print("Both counts 15, both zero-based ranks", RANK)
    print(first.cache_info())


if __name__ == "__main__":
    check()
