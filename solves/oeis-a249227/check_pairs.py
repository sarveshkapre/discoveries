"""Check the original pair-versus-complement condition on explicit words."""
from itertools import combinations, product


def allowed(block):
    for i, j in combinations(range(6), 2):
        others = sum(block[k] for k in range(6) if k != i and k != j)
        if 2 * (block[i] + block[j]) == others:
            return False
    return True


if __name__ == "__main__":
    blocks = {w for w in product(range(3), repeat=6) if allowed(w)}
    assert blocks == {w for w in product(range(3), repeat=6) if sum(w) % 3}
    for n in range(1, 7):
        count = sum(all(xs[i:i + 6] in blocks for i in range(n))
                    for xs in product(range(3), repeat=n + 5))
        assert count == 243 * 2**n
        print(n, count)
