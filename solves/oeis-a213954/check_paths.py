"""Independent path search on a 3 by n board. No column masks or transfer."""
from collections import Counter


def direct(n):
    cells = [(x, y) for x in range(n) for y in range(3)]
    adjacent = {p: [q for q in cells if sum(abs(a - b) for a, b in zip(p, q)) == 1]
                for p in cells}
    starts = Counter()
    ends = Counter()

    def visit(start, tip, unavailable):
        # The current tip's neighbors become forbidden only after leaving it.
        choices = [p for p in adjacent[tip] if p not in unavailable]
        if not choices:
            starts[start] += 1
            ends[tip] += 1
        else:
            forbidden = unavailable.union(adjacent[tip], [tip])
            for q in choices:
                visit(start, q, forbidden)

    for start in cells:
        visit(start, start, set())
    quarter = [(i, j) for i in range((n+1)//2) for j in range(2)]
    return tuple([table[p] for p in quarter] for table in (starts, ends))


def verify():
    starts, ends = {}, {}
    for n in range(2, 13):
        starts[n], ends[n] = direct(n)
        print(n, starts[n], ends[n])
    assert starts[6][1]-2*starts[5][1]-starts[2][0] == 1
    assert starts[10][2]-2*starts[9][2]-starts[6][0] == -26
    assert starts[8][3]-2*starts[7][3]-starts[4][0]+8 == -7
    for k, lo, rhs in [(0, 6, 2), (1, 6, 0), (2, 10, 0), (3, 7, -8)]:
        for n in range(lo, 13):
            assert starts[n][k]-2*starts[n-1][k]-starts[n-4][k] == rhs
    for n in range(2, 13):
        assert ends[n][1] == 2*(n-2) and not any(ends[n][3::2])


if __name__ == "__main__":
    verify()
