"""Match the emitted census to one successful C++ verdict per input row."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys


def inspect(k, cases, trace):
    lines = cases.decode('ascii').splitlines()
    nr = int(lines[0])
    rows = trace.decode('ascii').splitlines()
    if not nr or nr != len(rows) or nr+1 != len(lines):
        raise ValueError('truncated input or output')
    seen = set()
    by_length = Counter()
    total = maxnodes = layered = 0
    for raw, checked in zip(lines[1:], rows):
        i, c, lo, hi, *edges = map(int, raw.split())
        fields = checked.split()
        if (len(edges) != 2*(k-1) or (i,c) in seen or len(fields) != 7
                or [int(v) for v in fields[:4]] != [i,c,lo,hi] or fields[4] != 'closed'):
            raise ValueError('missing, duplicate or unsuccessful case')
        seen.add((i,c))
        by_length[c] += 1
        steps, branch = map(int, fields[5:])
        if steps < 0 or branch not in (0, 1):
            raise ValueError('invalid case summary')
        total += steps
        maxnodes = max(steps, maxnodes)
        layered += branch
    return dict(target=k, residual=len({i for i,c in seen}), cycle_cases=nr,
                by_length={str(c):n for c,n in sorted(by_length.items())},
                split_on_exterior_path=layered, search_nodes=total, maximum_nodes=maxnodes,
                input_sha256=sha256(cases).hexdigest(), trace_sha256=sha256(trace).hexdigest())


if __name__ == '__main__':
    k = int(sys.argv[1])
    if k not in (14, 15, 16):
        raise ValueError('expected 14, 15 or 16')
    expected = json.loads(Path(__file__).with_name('expected.json').read_text())[str(k)]
    report = inspect(k, Path(sys.argv[2]).read_bytes(), Path(sys.argv[3]).read_bytes())
    if report != expected:
        raise ValueError('different run, inspect the first mismatch')
    print(json.dumps(report, sort_keys=True))
