"""Check a positive search control directly by trial division."""
import sys

_, *lines = sys.stdin.read().splitlines()
weights = dict(tuple(map(int, line.split())) for line in lines if line.strip())
colors = set()
for number in range(1, 212):
    rest = number
    value = 0
    for prime, weight in sorted(weights.items()):
        while rest % prime == 0:
            rest //= prime
            value += weight
    assert rest == 1, number
    colors.add(value % 213)
assert len(colors) == 211
print("All 211 labels have distinct colors modulo 213.")
