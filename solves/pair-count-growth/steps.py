"""Rebuild the checkpoint table, using the logs of the offline verifier above 160 terms."""
import csv
import re
import struct
import sys
from collections import Counter
from itertools import combinations

def read(rows):
    with open(rows, encoding="ascii") as stream:
        head = None
        guard = None
        for s in stream:
            if s.startswith("prefix "):
                head, maximum, *_ = map(int, re.findall(r"\d+", s))
            if s.startswith("guard "):
                lo, guard, failure, old = map(int, re.findall(r"\d+", s))
                assert lo == 6 and failure == guard + 1 and old < 8
            if s.startswith("verified "):
                assert head is not None and guard is not None
                assert int(s.split()[1]) == head - 1
                yield head, maximum, guard, old
                head = guard = None
        assert head is guard is None

def table(seq, *logs):
    with open(seq, "rb") as stream:
        small = [x for x, in struct.iter_unpack("<I", stream.read(4*161))]
    assert len(small) == 161 and small[0] == 0
    results = []
    for n in range(1,161):
        c = Counter(x+y for x,y in combinations(small[:n],2))
        assert c[small[n-1]] == small[n]
        if n in (32,40,50,64,80,100,125,160):
            x = 6
            while c[x] >= 8:
                x += 1
            results.append((n, max(small[:n]), x-1, c[x]))
    for log in logs:
        results.extend(read(log))
    results.sort()
    assert results[0] == (32,21,34,6) and small[32] >= 10
    assert results[-1] == (100000000,70741034,141444399,7)
    for a,b in zip(results,results[1:]):
        assert a[0] < b[0] and a[1] <= b[1] <= a[2] <= b[2], (a,b)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["terms","maximum","guard_end","first_uncovered_pairs"])
    writer.writerows(results)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertion checks must be enabled")
    table(*sys.argv[1:])
