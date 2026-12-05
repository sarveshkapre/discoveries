"""Compute the interval Möbius value from the prime factors upward, independently of the Lean table."""
from math import isqrt


def factorizations(number, least=2):
    """Yield each ordered-nondecreasing multiplicative partition exactly once."""
    yield (number,)
    for divisor in range(least, isqrt(number) + 1):
        if number % divisor == 0:
            for suffix in factorizations(number // divisor, divisor):
                yield (divisor, *suffix)


def merged_pairs(factors):
    """A covering relation merges two factors. Repeated factors may give the same cover."""
    for i, first in enumerate(factors):
        for j in range(i + 1, len(factors)):
            rest = factors[:i] + factors[i + 1:j] + factors[j + 1:]
            yield tuple(sorted((*rest, first * factors[j])))


def interval_value(number):
    states = sorted(factorizations(number), key=lambda s: (-len(s), s))
    rank = {state: i for i, state in enumerate(states)}
    assert len(rank) == len(states)
    below = [0] * len(states)
    mu = []
    for i, state in enumerate(states):
        strict_lower = below[i]
        if i == 0:
            mu.append(1)
        else:
            assert strict_lower & 1
            total = 0
            while strict_lower:
                smallest_bit = strict_lower & -strict_lower
                total += mu[smallest_bit.bit_length() - 1]
                strict_lower ^= smallest_bit
            mu.append(-total)
        for coarser in merged_pairs(state):
            j = rank[coarser]
            assert j > i
            below[j] |= below[i] | (1 << i)
    assert states[-1] == (number,) and below[-1] == (1 << (len(states) - 1)) - 1
    return len(states), mu[-1]


if __name__ == "__main__":
    # Controls are the prime case, two comparable states, and prime-power vanishing.
    assert interval_value(7) == (1, 1)
    assert interval_value(6) == (2, -1)
    assert interval_value(16) == (5, 0)
    size, value = interval_value(2**7 * 3**6)
    assert (size, value) == (1752, -57)
    print(f"n = 93312, factorizations = {size}, interval Möbius value = {value}")
