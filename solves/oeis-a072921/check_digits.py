"""Check the one-based recurrence and show the slow drift of its normalized terms."""
from decimal import Decimal, localcontext
from hashlib import sha256

TABLE = "866bb4cbb23a032d293051550039c5bac9f8d6f1b30d41c5b4d52d2e6111de3c"


def from_history(size):
    """Recompute each of the first thousand terms from the entire earlier history."""
    history = [1]
    for _ in range(1, size):
        total = sum(int(c) for x in history for c in str(x))
        history.append(history[-1] + total)
    return history


def sod(n):
    total = 0
    while n:
        n, r = divmod(n, 10)
        total += r
    return total


def terms():
    x, y = 1, 2
    while True:
        yield x
        x, y = y, 2*y - x + sod(y)


def check():
    table = from_history(1000)
    data = "".join(f"{i} {x}\n" for i, x in enumerate(table, 1)).encode()
    assert sha256(data).hexdigest() == TABLE
    predicted = Decimal(9) / (2 * Decimal(10).ln())
    print(f"Limit from the theorem: {predicted:.12f}")
    print("n          a(n)                a(n)/(n² ln n)")
    for i, x in enumerate(terms(), 1):
        if i <= len(table):
            assert x == table[i - 1]
        if i in (1000, 10000, 100000, 1000000):
            ratio = Decimal(x) / (i*i * Decimal(i).ln())
            print(f"{i:<10} {x:<19} {ratio:.10f}")
        if i == 1000000:
            assert x == 27618443964373
            break


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 40
        check()
