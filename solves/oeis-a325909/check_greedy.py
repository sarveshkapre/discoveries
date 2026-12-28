"""Construct positive terms by searching in order and testing the signed sum."""
from hashlib import sha256
from itertools import count


def check(n):
    seen = set()
    values = []
    total = 0
    for i in range(1, n + 1):
        sign = -1 if i % 2 else 1
        z = next(x for x in count(1) if x not in seen and (total + sign * x) % i == 0)
        seen.add(z)
        values.append(z)
        total += sign * z
        block, pos = divmod(i - 1, 3)
        assert z == (3*block + 1, 6*block + 3, 3*block + 2)[pos]
        assert total == (sign * i if i % 3 else 0)
    assert {x for x in seen if x <= n} == {x for x in range(1, n + 1) if x % 6}
    data = ",".join(map(str, values[:66]))
    assert sha256(data.encode("ascii")).hexdigest() == (
        "8b766396f821be28828c32d01e343f3c2d352448ae544d83e3ac20a7a7d82b9d"
    )
    print("Matched all 66 source terms and", n, "direct greedy choices.")


if __name__ == "__main__":
    check(3000)
