"""Independent check using run lengths, with no bit reflection equations."""
from hashlib import sha256
from itertools import accumulate, groupby


def transform(n):
    if n == 0:
        return 0
    lengths = (len(list(group)) for _, group in groupby(format(n, "b")))
    return sum(1 << (end - 1) for end in accumulate(lengths))


def expected(count):
    values = [0, 1, 6]
    while len(values) < count:
        values.append(8 * values[-2] + (3 if len(values) % 2 else 6))
    return values


def check():
    data = ",".join(str(transform(n)) for n in range(8192))
    assert sha256(data.encode("ascii")).hexdigest() == (
        "acc9ab93581d4fa06b79f044e4aeea9111f924d6189d3ac5cd45ed8a68ddbc2b"
    )
    candidates = expected(1001)
    assert all(transform(x) == x for x in candidates)
    cutoff = 1 << 18
    fixed = [x for x in range(cutoff) if transform(x) == x]
    assert fixed == [x for x in candidates if x < cutoff]
    print("Matched 8192 entries and all fixed points below", cutoff, fixed)
    print("Checked the first", len(candidates), "predicted fixed points.")


if __name__ == "__main__":
    check()
