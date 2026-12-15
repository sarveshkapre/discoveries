"""Search 424-residue nonlinear colorings lifted from the known 213-coloring."""
from math import gcd

TABLE_213 = {
    2: 1, 3: 122, 5: 140, 7: 81, 11: 11, 13: 55, 17: 118, 19: 180,
    23: 16, 29: 36, 31: 167, 37: 72, 41: 114, 43: 24, 47: 186, 53: 200,
    59: 39, 61: 53, 67: 87, 71: 192, 73: 64, 79: 78, 83: 98, 89: 102,
    97: 105, 101: 165, 103: 184, 107: 20, 109: 30, 113: 44, 127: 61,
    131: 75, 137: 91, 139: 96, 149: 100, 151: 111, 157: 132, 163: 147,
    167: 150, 173: 157, 179: 160, 181: 170, 191: 174, 193: 197, 197: 198,
    199: 208, 211: 210,
}
PRIMES = tuple(TABLE_213)
FACTORS = [None, (None, None)]
for x in range(2, 212):
    i = next(i for i, p in enumerate(PRIMES) if x % p == 0)
    FACTORS.append((i, x // PRIMES[i]))
BITS = [0] * 212
for x in range(2, 212):
    i, prev = FACTORS[x]
    BITS[x] = BITS[prev] ^ (1 << i)


def add(rows, coeffs, value):
    while coeffs:
        high = coeffs.bit_length() - 1
        old = rows[high]
        if old is None:
            rows[high] = coeffs, value
            return True
        coeffs ^= old[0]
        value ^= old[1]
    return not value


def check(weights, delta):
    values = [0] * 212
    groups = [[] for _ in range(212)]
    groups[0].append(1)
    rows = [None] * len(PRIMES)
    for x in range(2, 212):
        i, prev = FACTORS[x]
        values[x] = (values[prev] + weights[i]) % 424
        r = values[x] % 212
        if len(groups[r]) == 2:
            return
        if groups[r]:
            y = groups[r][0]
            delta_xy = (values[x] - values[y]) % 424
            if not add(rows, BITS[x] ^ BITS[y], 1 ^ (delta_xy // 212)):
                return
        groups[r].append(x)
    for r, xs in enumerate(groups):
        for x in xs:
            for y in groups[(r - delta) % 212]:
                delta_xy = (values[x] - values[y]) % 424
                if not add(rows, BITS[x] ^ BITS[y], int(delta_xy == delta)):
                    return
    sol = 0
    for i, row in enumerate(rows):
        if row:
            coeffs, value = row
            if value ^ ((coeffs & sol).bit_count() & 1):
                sol |= 1 << i
    checked = [(values[x] + 212 * ((BITS[x] & sol).bit_count() & 1)) % 424 for x in range(1, 212)]
    used = set(checked)
    assert len(used) == 211
    assert all((x + delta) % 424 not in used for x in used)
    return {p: (weights[i] + 212 * ((sol >> i) & 1)) % 424 for i, p in enumerate(PRIMES)}


for u in range(1, 213):
    if gcd(u, 213) != 1:
        continue
    for offset in (0, 53, 107, 159):
        weights = [((u * TABLE_213[p] + offset) % 213) - offset for p in PRIMES]
        for delta in range(1, 212, 2):
            answer = check(weights, delta)
            if answer:
                print(delta, answer)
                quit()
print("No lift in the tested 213-coloring transforms.")
