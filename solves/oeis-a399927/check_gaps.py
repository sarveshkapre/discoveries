"""Direct gap and discrepancy checks. Only Python 3.10+ is needed."""

from functools import cache
from hashlib import sha256
from math import isqrt

TABLE = "5b9e33a8c98e2f983edf9991227a499921de6d501ea9fd7aa6bb700cd0b7c15a"


def split(n):
    k = (isqrt(8 * (n - 2) + 1) - 1) // 2
    left = 2 + k * (k - 1) // 2
    return left, n - left


@cache
def gap(n):
    if n <= 3:
        return (1,) * (n - 1)
    left, right = split(n)
    return gap(left) + (min(left, right),) + gap(right)


@cache
def least(n, ceiling):
    """Independent exhaustive decomposition at all occurrences of the maximum.

    With larger endpoints, a maximum m can occur only at m or n-m.
    Try the left occurrence, the right one, and both. Every remaining
    interval has strictly smaller interior, so the recursion is exact.
    """
    if n == 1:
        return ()
    choices = []
    for m in range(1, min(ceiling, n // 2) + 1):
        short = least(m, m - 1)
        if short is None:
            continue
        long = least(n - m, m - 1)
        if long is not None:
            choices.append(short + (m,) + long)
            choices.append(long + (m,) + short)
        if n > 2 * m:
            middle = least(n - 2 * m, m - 1)
            if middle is not None:
                choices.append(short + (m,) + middle + (m,) + short)
    return min(choices, default=None)


def word_check():
    word = []
    for n in range(1, 145):
        g = gap(n)
        assert g == least(n, n), n
        word.append(n)
        word.extend(g)
    for i, value in enumerate(word[:10000]):
        distance = next(t for t in range(1, value + 1)
                        if (t <= i and word[i - t] > value) or word[i + t] > value)
        assert distance == value
    data = "".join(f"{i} {v}\n" for i, v in enumerate(word[:10000], 1))
    assert sha256(data.encode()).hexdigest() == TABLE
    print("144 least gaps, 10000 distance tests and the reference digest passed.")


def seeds():
    # Directly compute every small gap count, independently of the packed
    # Lean witnesses and the interpolation between block endpoints.
    f = [0, 0, 1, 2]
    for n in range(4, 800001):
        left, right = split(n)
        f.append(f[left] + f[right])
    for K, c, sign in [(90000, 6020, 1), (800000, 6010, -1)]:
        bound = K * (K + 1) // 2 + 1
        worst = (0, 0)
        for k in range(2, K + 1):
            left = 2 + k * (k - 1) // 2
            # f(left) is 2 plus the sum of f(i) over i < k.
            if k == 2:
                total = 2
            else:
                total += f[k - 1]
            error = sign * (c * left - 10000 * total)
            error += 2 * k * (c if sign > 0 else 10000 - c)
            worst = max(worst, (error, k))
        assert 4 * worst[0] <= bound
        print(f"K={K}, maximum error bound {worst[0]} at k={worst[1]}, scale={bound}")


if __name__ == "__main__":
    word_check()
    seeds()
