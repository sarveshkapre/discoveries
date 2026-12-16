"""Certify all rows and all multiplicities at a chosen prime and level.

See notes.md for the finite exponent reduction and the transfer invariant.
"""

import argparse
from functools import cache
from math import comb, isqrt


def valuation_and_unit(value, prime):
    """Split a nonzero residue as prime**valuation times a unit."""
    valuation = 0
    while value % prime == 0:
        value //= prime
        valuation += 1
    return valuation, value


def certify(prime, level):
    if prime < 2 or any(prime % divisor == 0 for divisor in range(2, isqrt(prime) + 1)):
        raise ValueError("prime must be prime")
    if level < 1:
        raise ValueError("level must be positive")
    precision = 3 * level
    modulus = prime**precision
    digit_bound = precision
    alphabet = range(1, digit_bound + 1)
    scales = (prime**level, prime ** (level - 1))
    capacity = tuple(digit_bound * scale for scale in scales)
    stride = 1 + max(capacity)
    split = 3 * stride
    vector_size = 2 * split

    def state_index(side, phase, leftward):
        return side * split + phase * stride + leftward

    @cache
    def vertex(n, left, right):
        if min(left, right) < 0 or left + right >= n:
            return 0
        return comb(n - 1, left) * comb(n - 1 - left, right) % modulus

    @cache
    def row(letter, source):
        side, slot = divmod(source, split)
        phase, leftward = divmod(slot, stride)
        copies = letter * scales[side]
        left = leftward - (phase == 2)
        end_sign = 1 if side == 0 else -1
        ending = end_sign * vertex(copies, left, 0)
        edges = []
        for target_phase in range(phase, 3):
            minimum = 0 if target_phase == 1 else 1
            shift = (target_phase == 1) - (target_phase < 2)
            multiplicity = 2 if (phase, target_phase) == (0, 1) else 1
            for rightward in range(minimum, copies - left - shift):
                weight = vertex(copies, left, rightward + shift)
                if weight:
                    edges.append((state_index(side, target_phase, rightward), multiplicity * weight))
        return ending, edges

    start = [0] * vector_size
    for side in range(2):
        start[state_index(side, 0, 0)] = 1

    def advance(state, next_letter):
        return state, True

    return check_span(prime, precision, alphabet, start, row, advance)


def check_span(prime, precision, alphabet, start, row, advance):
    """Check vanishing outputs on the reachable module at each control state."""
    modulus = prime**precision
    vector_size = len(start)

    # Every normalized vector belongs to the reachable span for its control
    # state. Reduction cancels a residue with the same valuation and advances
    # to a later coordinate. No division by a nonunit is used as a scalar.
    pivots = {}
    frontier = []

    def insert(state, vector):
        for leading, value in enumerate(vector):
            if not value:
                continue
            valuation, unit = valuation_and_unit(value, prime)
            position = state, leading, valuation
            if position not in pivots:
                inverse = pow(unit, -1, modulus)
                vector = [0] * leading + [entry * inverse % modulus for entry in vector[leading:]]
                pivots[position] = vector
                frontier.append((state, vector))
                return
            previous = pivots[position]
            for index in range(leading, vector_size):
                vector[index] = (vector[index] - unit * previous[index]) % modulus

    insert(0, start)
    used = 0
    for state, prefix in frontier:
        active = [(index, value) for index, value in enumerate(prefix) if value]
        for next_letter in alphabet:
            step = advance(state, next_letter)
            if step is None:
                continue
            target_state, may_end = step
            ending = 0
            target = [0] * vector_size
            for source, value in active:
                terminal, edges = row(next_letter, source)
                ending += value * terminal
                for destination, weight in edges:
                    target[destination] += value * weight
            if may_end and ending % modulus:
                raise ArithmeticError(("reachable defect", prime, precision, state,
                                       used, next_letter, ending % modulus))
            insert(target_state, [value % modulus for value in target])
            used += 1
    return len(frontier), used


def certify_supported_shifts(prime, level):
    """Check the stronger congruence for every supported numerator monomial."""
    if prime < 2 or any(prime % divisor == 0 for divisor in range(2, isqrt(prime) + 1)):
        raise ValueError("prime must be prime")
    if level < 1:
        raise ValueError("level must be positive")

    precision = 3 * level
    modulus = prime**precision
    scales = (prime**level, prime ** (level - 1))
    stride = 1 + precision * scales[0]
    alphabet = [(value, bit) for value in range(1, precision + 1) for bit in (0, 1)]

    @cache
    def row(letter, source):
        side, left = divmod(source, stride)
        value, bit = letter
        copies = value * scales[side] - bit
        if left > copies:
            return 0, []
        initial = comb(copies, left) % modulus
        end = initial if side == 0 else -initial
        edges = []
        for right in range(copies - left + 1):
            weight = initial * comb(copies - left, right) % modulus
            if weight:
                edges.append((side * stride + right, weight))
        return end, edges

    def advance(state, letter):
        _, bit = letter
        if bit:
            run_length = (state + 1) % 3
            return run_length, run_length != 2
        if state != 2:
            return 0, True
        return None

    start = [0] * (2 * stride)
    start[0] = start[stride] = 1
    return check_span(prime, precision, alphabet, start, row, advance)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int, nargs="+")
    parser.add_argument("--level", type=int, default=1)
    parser.add_argument("--supported-shifts", action="store_true")
    options = parser.parse_args()
    run = certify_supported_shifts if options.supported_shifts else certify
    for prime in options.prime:
        vectors, checks = run(prime, options.level)
        print(f"p={prime}, r={options.level}: {vectors} spanning vectors, {checks} exact transitions", flush=True)
