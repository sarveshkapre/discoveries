"""Exact tests of the candidate cubic congruence for supported numerator shifts."""

from functools import cache
from itertools import product
from math import comb
from random import Random


def denominator_coefficient(copies, modulus, cut_ranges=None):
    """Compute a reciprocal-determinant coefficient or a restricted cut sum."""
    @cache
    def weight(n, left, right):
        return comb(n, left) * comb(n - left, right) % modulus

    prefixes = {0: 1}
    for index, copies_here in enumerate(copies):
        if index + 1 == len(copies):
            return sum(
                multiplicity * weight(copies_here, left, 0)
                for left, multiplicity in prefixes.items()
                if left <= copies_here
            ) % modulus
        following = {}
        for left, multiplicity in prefixes.items():
            bound = copies_here - left + 1
            if cut_ranges is None:
                allowed = range(bound)
            else:
                cut = cut_ranges[index]
                allowed = range(cut.start, min(cut.stop, bound))
            for right in allowed:
                contribution = multiplicity * weight(copies_here, left, right)
                if contribution:
                    following[right] = following.get(right, 0) + contribution
        prefixes = {
            right: multiplicity % modulus
            for right, multiplicity in following.items()
            if multiplicity % modulus
        }
    return 1


def supported_shifts(length):
    for shift in product((0, 1), repeat=length):
        runs = ''.join(map(str, shift)).split('0')
        if all(len(run) % 3 != 2 for run in runs):
            yield shift


def compare(prime, level, multiplicities, shift):
    modulus = prime ** (3 * level)
    coarse = tuple(prime ** (level - 1) * count - bit
                   for count, bit in zip(multiplicities, shift))
    fine = tuple(prime**level * count - bit
                 for count, bit in zip(multiplicities, shift))
    lower = denominator_coefficient(coarse, modulus)
    upper = denominator_coefficient(fine, modulus)
    return lower, upper


def compare_blocks(prime, level, multiplicities, shift, indices):
    modulus = prime ** (3 * level)

    def restricted(scale):
        copies = tuple(scale * count - bit for count, bit in zip(multiplicities, shift))
        cuts = tuple(range(index * scale, (index + 1) * scale) for index in indices)
        return denominator_coefficient(copies, modulus, cuts)

    return restricted(prime ** (level - 1)), restricted(prime**level)


def check_blocks():
    random = Random(331562)
    total = 0
    configurations = ((5, 1, 15), (7, 1, 15), (5, 2, 9), (7, 2, 9), (5, 3, 3))
    for prime, level, attempts in configurations:
        for length in range(2, 6):
            for shift in supported_shifts(length):
                for _ in range(attempts):
                    counts = tuple(random.randrange(1, 4) for _ in range(length))
                    indices = tuple(random.randrange(min(a, b) + 1)
                                    for a, b in zip(counts, counts[1:]))
                    lower, upper = compare_blocks(prime, level, counts, shift, indices)
                    assert lower == upper, (prime, level, counts, shift, indices, lower, upper)
                    total += 1
    # At the second level the upper-scale block of length p and the
    # corresponding individual lower-scale summand give different residues.
    assert denominator_coefficient((75, 49), 5**6, (range(5),)) == 626
    assert denominator_coefficient((15, 9), 5**6, (range(1),)) == 1
    print(f"{total} nested block comparisons and one failed single-prime block control")


def middle_shift_term(a, m, b, k):
    if k >= m or k > b:
        return 0
    return comb(m - 1, k) * comb(b, k) * comb(a + m - k - 1, a)


def check_isolated_shift_shells():
    random = Random(331563)
    checks = 0
    for prime, max_depth in ((5, 3), (7, 3), (11, 2)):
        for level in range(1, max_depth + 1):
            for alpha in range(1, level + 1):
                for beta in range(alpha, level + 1):
                    for _ in range(9):
                        a = prime**alpha * random.randrange(5)
                        m = prime**level * random.randrange(1, 5)
                        b = prime**beta * random.randrange(5)
                        modulus = prime ** (2 * alpha + beta)
                        shells = [0] * (alpha + 1)
                        for k in range(min(m - 1, b) + 1):
                            value = middle_shift_term(a, m, b, k)
                            if k % prime == 0:
                                value -= middle_shift_term(a // prime, m // prime, b // prime, k // prime)
                            depth = 0
                            quotient = k
                            while depth < alpha and quotient % prime == 0:
                                depth += 1
                                quotient //= prime
                            if depth == alpha:
                                assert value % modulus == 0, (prime, a, m, b, k, value)
                            shells[depth] = (shells[depth] + value) % modulus
                        assert not any(shells), (prime, a, m, b, alpha, beta, shells)
                        checks += 1
    print(f"{checks} exact unequal-depth checks, with each valuation shell checked separately")


def middle_shift(a, m, b):
    return sum(middle_shift_term(a, m, b, k) for k in range(min(m - 1, b) + 1))


def paired_shift_term(a, m, p, n, b, y):
    if y >= n or y > p:
        return 0
    return comb(p, y) * comb(n - 1, y) * comb(b + n - 1 - y, b) * middle_shift(a, m, p - y)


def three_shift_term(a, m, p, center, q, n, b, y, t):
    if y >= m or y > p or t >= n or t > q:
        return 0
    left = comb(p, y) * comb(m - 1, y) * comb(a + m - 1 - y, a)
    right = comb(q, t) * comb(n - 1, t) * comb(b + n - 1 - t, b)
    return left * right * middle_shift(p - y, center, q - t)


def check_overlapping_shifts():
    """Verify the signed representation and the stronger paired precision."""
    random = Random(331564)
    for a, m, b in product(range(7), range(1, 8), range(7)):
        signed = sum(
            (-1)**k * comb(m - 1, k) * comb(a + m - 1 - k, a - k)
            * comb(b + m - 1 - k, b - k)
            for k in range(min(a, m - 1, b) + 1)
        )
        assert middle_shift(a, m, b) == signed, (a, m, b)

    checks = 0
    for prime, level in ((5, 1), (7, 1), (5, 2), (7, 2), (5, 3)):
        scale = prime**level
        for alpha, beta in product(range(1, level + 1), repeat=2):
            for trial in range(6):
                a = prime**alpha * random.randrange(1, 4)
                b = prime**beta * random.randrange(1, 4)
                if trial == 0 and alpha == level:
                    a = 0
                if trial == 1 and beta == level:
                    b = 0
                m = scale * random.randrange(1, 3)
                n = scale * random.randrange(1, 3)
                middle = scale * (trial % 3)
                modulus = prime ** (level + alpha + beta)
                assert (middle_shift(a, m, b) -
                        middle_shift(a // prime, m // prime, b // prime)) % modulus == 0
                lower_arguments = tuple(value // prime for value in (a, m, middle, n, b))
                unit_sum = 0
                scaled_sum = 0
                for y in range(min(middle, n - 1) + 1):
                    term = paired_shift_term(a, m, middle, n, b, y)
                    scaled_sum += term
                    if y % prime:
                        unit_sum += term
                    else:
                        lower = paired_shift_term(*lower_arguments, y // prime)
                        assert (term - lower) % modulus == 0, (prime, level, alpha, beta, y)
                assert unit_sum % modulus == 0, (prime, level, a, m, middle, n, b)
                assert scaled_sum % prime**abs(alpha - beta) == 0
                copies = (a, m - 1, middle, n - 1, b)
                assert scaled_sum % modulus == denominator_coefficient(copies, modulus)
                checks += 1
    print(f"{checks} exact paired checks, including the unit shell and matched terms")


def check_three_shifts():
    random = Random(331565)
    checks = 0
    for prime, level in ((5, 1), (7, 1), (5, 2), (7, 2)):
        scale = prime**level
        for alpha, beta in product(range(1, level + 1), repeat=2):
            for trial in range(5):
                a = prime**alpha * random.randrange(1, 4)
                b = prime**beta * random.randrange(1, 4)
                if trial == 0 and alpha == level:
                    a = 0
                if trial == 1 and beta == level:
                    b = 0
                m, center, n = (scale * random.randrange(1, 3) for _ in range(3))
                p, q = ((0, scale), (scale, 0), (scale, scale),
                        (2 * scale, scale), (scale, 2 * scale))[trial]
                arguments = (a, m, p, center, q, n, b)
                lower_arguments = tuple(value // prime for value in arguments)
                modulus = prime ** (level + alpha + beta)
                shells = [0] * 4
                for y, t in product(range(min(p, m - 1) + 1), range(min(q, n - 1) + 1)):
                    term = three_shift_term(*arguments, y, t)
                    shell = int(y % prime != 0) + 2 * int(t % prime != 0)
                    if shell == 0:
                        lower = three_shift_term(*lower_arguments, y // prime, t // prime)
                        assert (term - lower) % modulus == 0, (prime, arguments, y, t)
                    shells[shell] += term
                assert not any(total % modulus for total in shells[1:]), (prime, arguments)
                total = sum(shells)
                assert total % prime ** (level - min(alpha, beta)) == 0
                copies = (a, m - 1, p, center - 1, q, n - 1, b)
                assert total % modulus == denominator_coefficient(copies, modulus)
                checks += 1
    print(f"{checks} exact three-shift checks, split into four cut shells")


def chain_shift_shells(a, shifts, separators, b, prime, modulus):
    """Sum the directed contraction by zero, one, or multiple unit cuts."""
    cuts = tuple(range(min(normal, shift - 1) + 1)
                 for normal, shift in zip(separators, shifts[1:]))
    weights = {}
    for cut in cuts[0]:
        initial = middle_shift(a, shifts[0], separators[0] - cut) % modulus
        weights[cut] = (0, initial, 0) if cut % prime else (initial, 0, 0)
    for index, (normal, shift) in enumerate(zip(separators, shifts[1:])):
        last = index + 1 == len(separators)
        following_cuts = (0,) if last else cuts[index + 1]
        following_weights = {}
        factors = {cut: comb(normal, cut) * comb(shift - 1, cut) % modulus
                   for cut in weights}
        for following in following_cuts:
            available = b if last else separators[index + 1] - following
            unit = int(following % prime != 0)
            sums = [0, 0, 0]
            for cut, subtotals in weights.items():
                factor = factors[cut] * comb(available + shift - cut - 1, available)
                for shell, subtotal in enumerate(subtotals):
                    sums[min(2, shell + unit)] += factor * subtotal
            following_weights[following] = tuple(total % modulus for total in sums)
        weights = following_weights
    return weights[0]


def check_isolated_chains():
    random = Random(331566)
    checks = 0
    for prime, level in ((5, 1), (7, 1), (5, 2), (7, 2), (5, 3)):
        scale = prime**level
        for alpha, beta in product(range(1, level + 1), repeat=2):
            for count in (4, 5, 8, 12):
                a = prime**alpha * random.randrange(1, 3)
                b = prime**beta * random.randrange(1, 3)
                shifts = tuple(scale * random.randrange(1, 3) for _ in range(count))
                separators = tuple(scale * random.randrange(1, 3) for _ in range(count - 1))
                if count == 8:
                    separators = (0,) + separators[1:]
                if count == 12 and beta == level:
                    b = 0
                modulus = prime**(3 * level)
                fine = chain_shift_shells(a, shifts, separators, b, prime, modulus)
                coarse = chain_shift_shells(
                    a // prime, tuple(shift // prime for shift in shifts),
                    tuple(normal // prime for normal in separators), b // prime,
                    prime, modulus,
                )
                target = prime ** (level + alpha + beta)
                assert (fine[0] - sum(coarse)) % target == 0, (prime, level, count, alpha, beta)
                assert fine[1] % target == 0 and fine[2] == 0, (prime, level, count, alpha, beta)
                interior = tuple(size for shift, normal in zip(shifts, separators)
                                 for size in (shift - 1, normal))
                copies = (a,) + interior + (shifts[-1] - 1, b)
                assert sum(fine) % modulus == denominator_coefficient(copies, modulus)
                checks += 1
    print(f"{checks} exact directed-chain checks for up to twelve shifts")


def check_adjacent_runs():
    checks = 0
    for prime in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        modulus = prime**3
        matrix = [[comb(prime - 1, left) * comb(prime - 1 - left, right) % modulus
                   for right in range(prime)] for left in range(prime)]
        vector = [1] + [0] * (prime - 1)
        for length in range(1, 41):
            vector = [sum(weight * entry for weight, entry in zip(row, vector)) % modulus
                      for row in matrix]
            if length == 3:
                assert vector[0] == 1
                for cut in range(1, prime):
                    assert vector[cut] % prime**2 == (
                        prime * (-1)**cut * pow(cut, -1, prime)
                    ) % prime**2
            if length % 3 != 2:
                assert vector[0] == 1, (prime, length, vector[0])
            else:
                assert vector[0] % prime == 0, (prime, length, vector[0])
            checks += 1
    print(f"{checks} first-scale adjacent-run checks and twelve first-order row checks")


def exact_digit_matrix(prime, left, right, residual, shifted, level=1, modulus=None):
    """Reduce exact fine/coarse multinomial quotients at a prime-power scale."""
    scale = prime**level
    if modulus is None:
        modulus = scale**3
    top = left + right + residual
    coarse_weight = comb(top, left) * comb(top - left, right)
    common_power = 1
    while coarse_weight % prime == 0:
        coarse_weight //= prime
        common_power *= prime
    inverse = pow(coarse_weight, -1, modulus)
    fine_top = scale * top + (scale - 1 if shifted else 0)
    matrix = []
    for u in range(scale):
        fine_left = scale * left + u
        row = []
        for v in range(scale):
            fine_right = scale * right + v
            value = 0
            if fine_left + fine_right <= fine_top:
                fine = comb(fine_top, fine_left) * comb(fine_top - fine_left, fine_right)
                numerator, remainder = divmod(fine, common_power)
                assert remainder == 0
                value = numerator * inverse % modulus
            row.append(value)
        matrix.append(row)
    return matrix


def boundary_projections(matrix, shifted, modulus):
    length = len(matrix)
    zero = [1] + [0] * (length - 1)
    last = [0] * (length - 1) + [1]
    signed = [(-1)**digit for digit in range(length)]
    binomial = [comb(length - 1, digit) for digit in range(length)]
    if shifted:
        pairs = ((zero, zero), (zero, last), (last, zero),
                 (binomial, last), (last, signed), (binomial, signed))
    else:
        pairs = tuple(product((zero, binomial), (zero, signed)))
    return tuple(
        sum(entry * left_weight * right_weight
            for row, left_weight in zip(matrix, left_vector)
            for entry, right_weight in zip(row, right_vector)) % modulus
        for left_vector, right_vector in pairs
    )


def check_first_scale_blocks():
    random = Random(331567)
    projections = 0
    paths = 0
    for prime in (5, 7, 11, 13, 17, 19):
        modulus = prime**3
        zero = [1] + [0] * (prime - 1)
        choices = (0, 1, 2, prime - 1, prime, prime + 1, 2 * prime, prime**2 + 1)
        for _ in range(50):
            coarse_parts = tuple(random.choice(choices) for _ in range(3))
            for shifted in (0, 1):
                matrix = exact_digit_matrix(prime, *coarse_parts, shifted)
                values = boundary_projections(matrix, shifted, modulus)
                assert all(value == 1 for value in values), (prime, coarse_parts, shifted)
                projections += len(values)
        for _ in range(20):
            runs = tuple(random.choice((0, 1, 3, 4, 6, 7)) for _ in range(4))
            pattern = (1,) * runs[0]
            for run in runs[1:]:
                pattern += (0,) + (1,) * run
            high_cuts = (0,) + tuple(random.randrange(9) for _ in pattern[1:]) + (0,)
            residue = zero
            for index, shifted in enumerate(pattern):
                matrix = exact_digit_matrix(
                    prime, high_cuts[index], high_cuts[index + 1],
                    random.randrange(13), shifted,
                )
                residue = [sum(weight * entry for weight, entry in zip(residue, col))
                           % modulus for col in zip(*matrix)]
            assert residue[0] == 1, (prime, pattern, high_cuts)
            paths += 1
    print(f"{projections} exact first-scale projections and {paths} full normalized blocks")


def check_higher_scale_projections():
    checks = 0
    for prime, level in ((5, 2), (7, 2), (11, 2), (5, 3)):
        modulus = prime ** (3 * level)
        parts = ((0, 0, 0), (0, 0, 1), (1, 2, 3), (prime, prime, 0),
                 (prime, prime, prime), (prime - 1, 1, prime - 1))
        for coarse_parts, shifted in product(parts, (0, 1)):
            fine = exact_digit_matrix(prime, *coarse_parts, shifted, level, modulus)
            coarse = exact_digit_matrix(prime, *coarse_parts, shifted, level - 1, modulus)
            expected = boundary_projections(coarse, shifted, modulus)
            assert boundary_projections(fine, shifted, modulus) == expected, (
                prime, level, coarse_parts, shifted
            )
            checks += len(expected)
    print(f"{checks} exact higher-scale boundary projections")


def check_ordered_products():
    random = Random(331568)
    identity = (1, 0, 0, 1)

    def ordered_product(prime, scale, coefficients, modulus):
        current = identity
        for index in range(1, scale):
            unit = index
            power = 1
            while unit % prime == 0:
                unit //= prime
                power *= prime
            x = scale // power * pow(unit, -1, modulus) % modulus
            powers = tuple(pow(x, degree, modulus) for degree in range(1, len(coefficients) + 1))
            matrix = tuple(constant + sum(coefficient * xp for coefficient, xp in zip(row, powers))
                           for constant, row in zip(identity, zip(*coefficients)))
            a, b, c, d = current
            e, f, g, h = matrix
            current = tuple(value % modulus for value in
                            (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h))
        return current

    checks = 0
    for prime, level in ((5, 1), (5, 2), (7, 2), (5, 3), (7, 3), (5, 4), (7, 4)):
        scale = prime**level
        modulus = scale**3
        for _ in range(20):
            coefficients = tuple(tuple(random.randrange(-8, 9) for _ in identity) for _ in range(5))
            assert ordered_product(prime, scale, coefficients, modulus) == (
                ordered_product(prime, scale // prime, coefficients, modulus)
            ), (prime, level, coefficients)
            checks += 1
    assert ordered_product(3, 3, (identity,), 27) != identity
    print(f"{checks} ordered matrix-product checks and one prime-three negative control")


def check():
    random = Random(331562)
    total = 0
    for prime, level, length_limit in ((5, 1, 10), (7, 1, 10), (5, 2, 6)):
        for length in range(2, length_limit + 1):
            for shift in supported_shifts(length):
                lower, upper = compare(prime, level, (1,) * length, shift)
                assert lower == upper, (prime, level, shift, lower, upper)
                total += 1
        for length in range(2, 9):
            for shift in supported_shifts(length):
                counts = tuple(random.randrange(1, 5) for _ in range(length))
                lower, upper = compare(prime, level, counts, shift)
                assert lower == upper, (prime, level, shift, counts, lower, upper)
                total += 1
    assert compare(5, 1, (1, 1), (1, 1)) == (1, 70)
    print(f"{total} exact supported-shift comparisons and one excluded-shift control")


if __name__ == '__main__':
    check()
    check_blocks()
    check_isolated_shift_shells()
    check_overlapping_shifts()
    check_three_shifts()
    check_isolated_chains()
    check_adjacent_runs()
    check_first_scale_blocks()
    check_higher_scale_projections()
    check_ordered_products()
