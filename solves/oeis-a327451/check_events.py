"""Literal digit and least-unused simulation with no accelerated runs. Python 3.9+."""

from hashlib import sha256


def predict(k):
    b, c = 10 ** (k + 2), 2 * k + 4
    return [
        (10*b+c+9, 20*b-2), (20*b+c+3, 40*b-1), (20*b+c+4, 60*b-1),
        (20*b+c+6, 80*b), (30*b+c+5, 60*b-1), (30*b+c+6, 90*b-1),
        (30*b+c+8, 120*b), (40*b+c+7, 80*b-2), (40*b+c+8, 120*b-2),
        (50*b+c+9, 100*b-1), (50*b+c+10, 150*b-1), (60*b+c+10, 120*b-2),
        (60*b+c+11, 180*b-2), (70*b+c+12, 140*b-1), (70*b+c+13, 210*b-1),
        (80*b+c+13, 160*b),
    ]


def simulate(limit):
    x, y = 1, 2
    used = {1, 2}
    gap = 3
    events = []
    digest = sha256(b"1 1\n2 2\n")
    for n in range(3, limit + 1):
        if set(str(x)).isdisjoint(str(y)):
            z = x + y
            events.append((n, z))
        else:
            while gap in used:
                gap += 1
            z = gap
        used.add(z)
        x, y = y, z
        if n <= 10_000:
            digest.update(f"{n} {z}\n".encode())
    return digest.hexdigest(), events


if __name__ == "__main__":
    digest, actual = simulate(999_999)
    assert digest == "570a12d7f8b0dd1c1b3185853eef599e1997bb8d694991f4e862514a2d4eded6"
    assert actual[42] == (107, 239)
    early = [
        (125, 198), (212, 399), (213, 599), (215, 800),
        (310, 599), (311, 899), (313, 1200), (411, 798),
        (412, 1198), (513, 999), (514, 1499), (614, 1198),
        (615, 1798), (715, 1399), (716, 2099), (815, 1600),
    ]
    assert actual[43:] == early + predict(0) + predict(1) + predict(2)
    print("Matched all 10,000 source terms and all 64 additions from 108 through 999,999.")
