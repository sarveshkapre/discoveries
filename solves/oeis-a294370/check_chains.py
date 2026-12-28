"""Independent greedy construction by testing collisions of future outputs."""


from hashlib import sha256


def digest(values):
    return sha256(",".join(map(str, values)).encode()).hexdigest()


def strip(x, base):
    while x % base == 0:
        x //= base
    return x


def greedy(i, j, limit):
    values = [0]
    occupied = set()
    candidate = 1
    for n in range(1, limit+1):
        if n % i == 0:
            out = j * values[n//i]
        else:
            # Two forward chains intersect exactly when their stripped roots agree.
            while strip(candidate, j) in occupied:
                candidate += 1
            out = candidate
            occupied.add(strip(out, j))
        values.append(out)
    assert len(set(values)) == len(values)
    return values


def expected(i, j):
    small, large = sorted((i, j))
    roots = set()
    q = 0
    while q*large + 1 < (q+1)*small:
        roots.update(range(q*large+1, (q+1)*small))
        q += 1
    if large == small + 1:
        roots.add(small * large)
    return roots


def check():
    # Digest all terms in the OEIS S, T and U lines as comma-separated integers.
    assert digest(greedy(2, 3, 66)[1:]) == (
        "1d8fa871627a57bc15f93062d0e162e41d6cd09398d69bc17ca00558371f0870"
    )
    assert digest(greedy(3, 2, 67)[1:]) == (
        "877cd6b9a97d3765361fb13217b4d905846a421657dc95edd568f004f94b04c4"
    )
    limit = 2048
    cases = 0
    for i in range(2, 21):
        for j in range(2, 21):
            if i == j:
                continue
            values = greedy(i, j, limit)
            fixed = {n for n in range(1, limit+1) if values[n] == n}
            assert fixed == expected(i, j)
            cases += 1
    print("Both source prefixes agree. Checked", cases, "ordered pairs through", limit)
    print("Fixed points for (2, 3)", sorted(expected(2, 3)))


if __name__ == "__main__":
    check()
