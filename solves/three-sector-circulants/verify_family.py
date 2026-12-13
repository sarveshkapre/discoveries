"""Verify each proposed generator pair by cyclic interval coverage."""


def reached_intervals(radius, modulus, step):
    intervals = []
    for y in range(-radius, radius + 1):
        limit = radius - abs(y)
        left = 0 if y < 0 else -limit
        size = limit - left + 1
        start = (y * step + left) % modulus
        if start + size <= modulus:
            intervals.append((start, start + size))
        else:
            intervals.extend(((start, modulus), (0, start + size - modulus)))
    return intervals


def first_missing(radius, modulus, step):
    reached = 0
    for start, end in sorted(reached_intervals(radius, modulus, step)):
        if start > reached:
            return reached
        reached = max(reached, end)
    return reached if reached < modulus else None


def verify(k, s):
    t = k + 2 * s + 2
    m = t * (k - s + 1) - s - 1
    assert m == (9 * k * k + 22 * k + 9) // 8
    assert 1 < m - t < m
    assert first_missing(k, m, -t) is None
    assert first_missing(k - 1, m, -t) == k


def main():
    for k in range(1, 1501):
        s = k // 4
        verify(k, s)
        if k % 4 == 3:
            verify(k, s + 1)
    print("All 1875 proposed normalized pairs have exact radius k through k=1500.")


if __name__ == "__main__":
    main()
