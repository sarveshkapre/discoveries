"""Compare the paired generating functions with Theorems 1–4 of Stufken and Tang.

The independent counter uses only the order, parity, and sum constraints
on signed tuples. It never uses the distinguished gap or the series.
The index-zero coefficient is a bookkeeping convention.
"""
from functools import cache


@cache
def prefix(length, smallest, largest, step, total):
    """Number of sorted arithmetic-progression tuples with this exact sum."""
    if total < length*smallest or total > length*largest:
        return 0
    if not length:
        return int(total == 0)
    return sum(prefix(length-1, x, largest, step, total-x)
               for x in range(smallest, min(total//length, largest)+1, step))


def direct(d, index):
    assert d >= 2 and index >= 1
    m = d+2
    odd = index % 2
    step = 1 + odd
    limit = index if odd else index//2
    cap = limit - 2*odd
    answer = 0
    for u in range(-cap, cap+1, step):
        lo = abs(u)
        for padding in range(limit//(2*step)+1):
            total = limit + u - 2*step*padding
            if not d % 2:
                # Signed last coordinate u. All first m coordinates are nonpositive.
                answer += prefix(m, lo, cap, step, total)
                # Signed coordinate m. The last is strictly below -|u|.
                other = range(lo+step, cap+1, step)
            else:
                # Signed coordinate m. The last is any admissible nonpositive value.
                other = range(0, limit+1, step)
            for last in other:
                answer += prefix(m-1, lo, cap, step, total-last)
    return answer


def series(d, last):
    r = d+2-d%2
    values = [1] + [0]*last
    for size in [4, r-1, r+1, *range(2, 2*r, 2), *([2] if d%2 else [])]:
        for j in range(size, last+1):
            values[j] += values[j-size]
    if d % 2:
        return values
    return [sum(values[n-2*i] for i in range(min(r, n//2)+1)) for n in range(last+1)]


def main():
    tested = 0
    for d in range(2, 12):
        values = series(d, 100)
        for n in range(1, 53):
            actual = direct(d, n)
            assert actual == values[n], (d, n, actual, values[n])
            tested += 1
        if d <= 4:
            print("strength", d, "indices 1..52")
            print(*values[1:53])
        if not d % 2:
            other = series(d+1, 100)
            shift = 2*(d+3)
            assert values[:shift] == other[:shift]
            assert other[shift] == values[shift]+1
            for n in range(shift, len(other)):
                assert other[n] == values[n]+other[n-shift]
            print("strengths", d, d+1, "first difference", shift,
                  "counts", values[shift], other[shift])
    print("Signed-tuple comparisons:", tested)


if __name__ == "__main__":
    main()
