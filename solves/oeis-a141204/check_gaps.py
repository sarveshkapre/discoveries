"""Greedy integer construction, prefix comparisons and gap identities."""

from hashlib import sha256

# SHA-256 of the 420 data lines in each OEIS b-file, normalized as
# decimal index, space, decimal value, LF. Ignore comments and blank lines.
TABLES = (
    "ecd769cba854fea94b4e6318e37a91afca51f841ee1071bb8bb28b1e94b84555",
    "ed8b1f7f01a9db11583ec3ca771b7e28e9c072ececa80d98bf927b91afeb86d8",
    "1e024af6f9ef9740bce4dda27ac23b68d5e12b5e385d0c5cd4a70613fdce023e",
    "c7b8065ee4758dbbe11393f5a2b94f9e7fb1001d1dfd8535e4d78794bbeb9f46",
)


def check(size=1_000_000):
    blocked_x, blocked_y = bytearray(6 * size + 1), bytearray(4 * size + 1)
    x = y = 0
    u, v = [0], [0]
    prefix = []
    for n in range(1, size + 1):
        x += 1
        y += 1
        while blocked_x[x]:
            x += 1
        while blocked_y[y]:
            y += 1
        u.append(2 * x + y)
        v.append(x + y)
        assert u[-1] > u[-2] and v[-1] > v[-2]
        blocked_x[u[-1]] = blocked_y[v[-1]] = 1
        i, j = x - n, y - n
        assert 0 <= i < n and u[i] < x < u[i + 1]
        assert 0 <= j < n and v[j] < y < v[j + 1]
        if n >= 32:
            assert 5 * (max(i, j) + 1) <= 4 * n
        if n <= 420:
            prefix.append((x, u[-1], y, v[-1]))

    for values, expected in zip(zip(*prefix), TABLES):
        rows = "".join(f"{i} {a}\n" for i, a in enumerate(values, 1))
        assert sha256(rows.encode("ascii")).hexdigest() == expected
    print(f"Four 420-term tables matched. Verified both gaps through {size:,}.")


if __name__ == "__main__":
    check()
