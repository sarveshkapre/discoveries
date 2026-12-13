"""Independent short-word tests of the endpoints, query update and area bounds."""
from itertools import product, accumulate
from pathlib import Path


def check(word):
    n = len(word)
    u = list(accumulate(word, initial=0))
    literal = {t: [s for s in range(t) if u[t] == u[s] + 1 and
                   sum(u[i] - u[s] for i in range(s, t)) == -1]
               for t in range(n) if word[t] == 1}
    pending = {}
    b = area = 0
    for s in reversed(range(n)):
        for t, (z, r) in list(pending.items()):
            z += word[s]
            r += z
            if z == r == 0:
                del pending[t]
            else:
                pending[t] = (z, r)
        if word[s] == 1:
            pending[s] = (-1, -1)
        else:
            b += 1
        assert set(pending) == {t for t, ws in literal.items() if t >= s and
                                all(e < s for e in ws)}
        for t, (z, r) in pending.items():
            assert (z, r) == (u[t]-1-u[s], sum(u[t]-1-u[i] for i in range(s, t+1)))
        area += (n-s-1)*word[s]
        z = u[s]-u[n]
        assert area == sum(u[i]-u[s] for i in range(s, n))
        assert z*(z+1)-2*b*b <= 2*area <= 2*(b-z)**2-z*(z-1)
    witnessed = sum(bool(ws) for ws in literal.values())
    for q in (2, 4, 5):
        assert q*u[n]-b-q*len(pending) == q*witnessed-(q+1)*b
    return witnessed, any(len(ws)>1 for ws in literal.values())


def table(q):
    rows = Path(f'q{q}.txt').read_text().strip().splitlines()
    assert rows[0] == 'depth kept rejected'
    counts = [tuple(map(int, row.split())) for row in rows[1:-1]]
    previous = 0
    for depth, (i, kept, rejected) in enumerate(counts):
        assert i == depth and min(kept, rejected) >= 0
        assert kept+rejected == (2*previous if i else 1)
        previous = kept
    assert previous == 0
    k, r = sum(x[1] for x in counts), sum(x[2] for x in counts)
    last = max(i for i, a, b in counts if a)
    assert k+1 == r and rows[-1] == f'q={q} kept={k} rejected={r} deepest={last}'
    print(rows[-1])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so that assertions are evaluated.')
    assert check((-1, 1, 1, 1))[0] == 1
    words = multiple = 0
    for length in range(15):
        for word in product((-1, 1), repeat=length):
            words += 1
            multiple += check(word)[1]
    assert multiple > 0
    print(f'words={words} words_with_multiple_witnesses_for_one_step={multiple}')
    table(4)
    table(5)
