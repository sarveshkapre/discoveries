"""Direct one-based exact-integer evaluation of Wang's four sums."""

from math import comb


def choose(n, r):
    if r < 0:
        return 0
    if r == 0:
        return 1
    return comb(n, r)


def sums(t, i, j, l1, l2):
    first = second = third = fourth = 0
    for k in range(1, t+1):
        head = choose(k+i-2, i-1)
        tail = choose(t-k+l1-i, l1-i)
        edge = choose(k+j-3, j-1)
        for s in range(k, t+1):
            w = head * tail * choose(s+j-3, j-2)
            first += w * choose(t-s+l2-j+1, l2-j+1)
            third += w * choose(t-s+l2-j+2, l2-j+1)
        second += (head * choose(t-k+l1-i+1, l1-i) * edge
                   * choose(t-k+l2-j+2, l2-j+1))
        fourth += head * tail * edge * choose(t-k+l2-j+1, l2-j+1)
    return first, second, third, fourth


def check():
    strict = equal = 0
    for t in range(16):
        for i in range(1, 13):
            for l2 in range(1, 13):
                for j in range(1, l2+1):
                    a, b, c, d = sums(t, i, j, i, l2)
                    for l1 in range(i, 13):
                        w, x, y, z = sums(t, i, j, l1, l2)
                        assert y*a <= w*c and x*d >= z*b
                        if j == 1 or t <= 1:
                            assert w*x == y*z
                            equal += 1
                        else:
                            assert w*x > y*z
                            strict += 1
    print(strict, "strict cases and", equal, "equalities")


if __name__ == "__main__":
    check()
