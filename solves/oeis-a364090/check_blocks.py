"""Cross-check the two conventions for Martins's sequence, offline."""

from bisect import bisect_left
from hashlib import sha256
from itertools import accumulate


def check(count: int = 250_000) -> None:
    # Literal construction. The two seed values have separate turns.
    terms = [1, 1]
    j = 0
    while len(terms) < count:
        step = terms[j]
        for _ in range(min(step, count - len(terms))):
            terms.append(terms[-1] + step)
        j += 1

    # Digest of comma-separated values in the 57-row OEIS table.
    prefix = ",".join(map(str, terms[:57])).encode("ascii")
    assert sha256(prefix).hexdigest() == (
        "1de1e3e4b1205c34aac4c74321337febb2c334e53a674f126de6a5932f78cfa4"
    )

    ends = list(accumulate(terms[:j], initial=0))
    squares = list(accumulate((x * x for x in terms[:j]), initial=0))
    for n in range(3, count + 1):
        i = bisect_left(ends, n - 2)
        h = n - 2 - ends[i - 1]
        assert 1 <= h <= terms[i - 1]
        assert terms[n - 1] == 1 + squares[i - 1] + h * terms[i - 1]
        assert n * n <= 9 * i * terms[n - 1]
        assert terms[n - 1] <= n * terms[i - 1]
        if i >= 2:
            assert i * terms[i // 2 - 1] <= 2 * n
    print(f"OEIS prefix matched. Checked {count:,} positions across {j} blocks.")


if __name__ == "__main__":
    check()
