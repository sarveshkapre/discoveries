"""Independent finite program and counting checks. Python standard library."""

from itertools import product


def words(n):
    return {"".join(s) for s in product("01", repeat=n)}


def valid(n, pool):
    available = pool | {"0", "1"}
    if any(not 2 <= len(w) < n for w in pool):
        return False
    for w in sorted(pool | words(n), key=len):
        if len(w) >= 2 and not any(
            w[:i] in available and w[i:] in available for i in range(1, len(w))
        ):
            return False
    return True


def program(n):
    if n <= 2:
        return set()
    k = n // 2
    result = program(k)
    if k >= 2:
        result.update(words(k))
    if n % 2:
        result.update(w for w in words(k+1) if w[0] == "1" or w[-1] == "0")
    return result


def all_programs(n):
    candidates = sorted({w for k in range(2, n) for w in words(k)})
    for mask in range(1 << len(candidates)):
        pool = {w for i, w in enumerate(candidates) if mask >> i & 1}
        if valid(n, pool):
            yield pool


def check():
    for n, expected in enumerate([0, 0, 3, 4], 1):
        sizes = [len(pool) for pool in all_programs(n)]
        assert min(sizes) == expected
        print(n, "minimum", expected, "feasible pools", len(sizes))

    for n in range(1, 17):
        pool = program(n)
        assert valid(n, pool)
        if n <= 12:
            expected = [0, 0, 3, 4, 10, 11, 23, 20, 44, 42, 90, 75]
            assert len(pool) == expected[n-1]
        if n >= 3:
            N, c = 2**n, len(pool)
            assert 4*c <= N+8 and (c-1)**2 + 2 < 4*N
    print("Constructed and verified all targets through length 16.")

    # Test the strict capacity comparison without using concavity or AM-GM.
    for n in range(3, 10):
        N, c = 2**n, len(program(n))
        for m in range(1, N+1):
            for s in range(c+m):
                k = max(2, s) if s <= 4 else s - 1
                assert (N-m)**2 + 2*k*(c+m-1-s) < N**2
    print("Exhausted all integer capacity parameters for n = 3 through 9.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    check()
