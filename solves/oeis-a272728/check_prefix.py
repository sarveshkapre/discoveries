"""Direct one-based check. Build A272727 literally by prefix reversal."""


def heights(limit):
    prefix = []
    result = [None]  # A272728 starts at 1.
    for i in range(2 * limit):
        prefix.append(sum(x == y for x, y in zip(prefix, reversed(prefix))))
        if i % 2:
            result.append(prefix[-1] - (i + 1) // 2)
    return result


if __name__ == "__main__":
    k_max = 11
    a = heights(2**k_max - 1)
    first = []
    for k in range(1, k_max + 1):
        start = a.index(k - 1)
        assert start == 2**k - k
        assert a[start:start + k] == list(reversed(range(k)))
        first.append(start)
    print(first)
