"""Evaluate Ulas–Żmija partition counts modulo a power of the base."""

from collections import deque
from math import comb


def section_polynomial(base: int, colors: int, degree: int, modulus: int) -> list[int]:
    denominator_exponent = (base - 1) * colors

    # Compute (1+x+...+x^(base-1))^(degree+colors).
    coefficients = [1]
    for _ in range(degree + colors):
        next_coefficients = []
        window = 0
        for index in range(len(coefficients) + base - 1):
            if index < len(coefficients):
                window += coefficients[index]
            if index >= base:
                window -= coefficients[index - base]
            next_coefficients.append(window % modulus)
        coefficients = next_coefficients

    # Repeated prefix sums divide by (1-x)^denominator_exponent.
    for _ in range(denominator_exponent):
        for index in range(1, len(coefficients)):
            coefficients[index] = (coefficients[index] + coefficients[index - 1]) % modulus

    stop = (base - 1) * degree + 1
    assert not any(coefficients[stop:])
    return coefficients[:stop]


def transition_row(polynomial: list[int], base: int, degree: int, row: int, digit: int) -> tuple[int, ...]:
    coefficients = []
    for column in range(degree + 1):
        index = base * row + digit - column
        coefficient = polynomial[index] if 0 <= index < len(polynomial) else 0
        coefficients.append(coefficient)
    return tuple(coefficients)


def apply_matrix(matrix: tuple, state: tuple[int, ...], modulus: int) -> tuple[int, ...]:
    return tuple(
        sum(coefficient * value for coefficient, value in zip(row, state)) % modulus
        for row in matrix
    )


def multiply_matrices(left: tuple, right: tuple, modulus: int) -> tuple:
    columns = tuple(zip(*right))
    return tuple(
        tuple(sum(a * b for a, b in zip(row, column)) % modulus for column in columns)
        for row in left
    )


class Sections:
    """Iterate Cartier sections of P(x) H(x)/(1-x)^degree, low digit first."""

    def __init__(self, base: int, colors: int, precision: int):
        self.base = base
        self.modulus = base**precision
        self.degree = max(0, precision + (base - 2) * colors - 1)
        self.polynomial = section_polynomial(base, colors, self.degree, self.modulus)
        self.initial = tuple(
            (-1)**index * comb(self.degree, index) % self.modulus
            for index in range(self.degree + 1)
        )
        self.matrices = tuple(
            tuple(
                transition_row(self.polynomial, base, self.degree, row, digit)
                for row in range(self.degree + 1)
            )
            for digit in range(base)
        )

    def step(self, state: tuple[int, ...], digit: int, modulus: int | None = None) -> tuple[int, ...]:
        modulus = self.modulus if modulus is None else modulus
        return apply_matrix(self.matrices[digit], state, modulus)

    def residue(self, n: int) -> int:
        state = self.initial
        while n:
            n, digit = divmod(n, self.base)
            state = self.step(state, digit)
        return state[0]


def recurrence_values(base: int, colors: int, precision: int, last: int) -> list[int]:
    """Independent recurrence after multiplying by (1-x)^(base*colors)."""
    modulus = base**precision
    left = [(-1)**j * comb(base * colors, j) for j in range(1, base * colors + 1)]
    right = [(-1)**j * comb(colors, j) for j in range(colors + 1)]
    values = [1]
    for index in range(1, last + 1):
        value = -sum(left[j - 1] * values[index - j] for j in range(1, min(len(left), index) + 1))
        if index % base == 0:
            quotient = index // base
            value += sum(right[j] * values[quotient - j] for j in range(min(colors, quotient) + 1))
        values.append(value % modulus)
    return values


def check_digit_two_identities() -> None:
    for modulus, degree, first, last in [(2, 5, 2, 6), (3, 2, 0, 2), (8, 6, 2, 18)]:
        polynomial = section_polynomial(6, 1, degree, modulus)
        coefficients = [1]
        for _ in range(degree + 1):
            coefficients = [
                sum(coefficients[max(0, i - 5):i + 1]) % modulus
                for i in range(len(coefficients) + 5)
            ]
        product = [
            sum((-1)**j * comb(5, j) * polynomial[i - j]
                for j in range(6) if 0 <= i - j < len(polynomial)) % modulus
            for i in range(len(coefficients))
        ]
        assert product == coefficients
        matrix = tuple(transition_row(polynomial, 6, degree, row, 2) for row in range(degree + 1))
        identity = tuple(tuple(int(i == j) for j in range(degree + 1)) for i in range(degree + 1))
        powers = [identity]
        for _ in range(last):
            powers.append(multiply_matrices(matrix, powers[-1], modulus))
        if modulus == 3:
            assert not any(any(row) for row in powers[last])
        else:
            assert powers[first] == powers[last]
        if modulus == 8:
            initial = tuple((-1)**i * comb(degree, i) % modulus for i in range(degree + 1))
            state16 = apply_matrix(powers[16], initial, modulus)
            assert state16[0] == 4
            assert apply_matrix(powers[8], state16, modulus)[0] == 0


def check_no_zero_subsequence_mod_eight() -> int:
    sections = Sections(6, 1, 3)
    initial = tuple(value % 8 for value in sections.initial)
    pending = deque([initial])
    seen = {initial}
    while pending:
        state = pending.popleft()
        assert any(state)
        for digit in range(sections.base):
            following = sections.step(state, digit, 8)
            if following not in seen:
                seen.add(following)
                pending.append(following)
    return len(seen)


def repeated_digit_witness(precision: int) -> int:
    """Return a number of repeated 2 digits giving divisibility by 6^precision."""
    precision = max(3, precision)
    sections = Sections(6, 1, precision)
    modulus = sections.modulus
    burn_in = (sections.degree + 2) * 2 * precision + 16
    length = 16 * ((burn_in + 15) // 16)
    powers = [sections.matrices[2]]
    for _ in range(max(length.bit_length() - 1, precision + 1)):
        powers.append(multiply_matrices(powers[-1], powers[-1], modulus))
    state = sections.initial
    for j in range(length.bit_length()):
        if length & (1 << j):
            state = apply_matrix(powers[j], state, modulus)
    assert state[0] % 8 == 4
    for s in range(precision - 2):
        if state[0] % (2 ** (s + 3)):
            state = apply_matrix(powers[s + 3], state, modulus)
            length += 2 ** (s + 3)
        assert state[0] % (2 ** (s + 3)) == 0
    assert state[0] == 0
    return length


if __name__ == "__main__":
    for base, colors, precision in [(4, 1, 5), (6, 1, 6), (6, 2, 4), (10, 1, 5), (12, 3, 4)]:
        sections = Sections(base, colors, precision)
        direct = recurrence_values(base, colors, precision, 5000)
        assert all(sections.residue(n) == value for n, value in enumerate(direct))
        first_zero = next((n for n, value in enumerate(direct) if value == 0), None)
        print(base, colors, precision, sections.degree, first_zero)
    check_digit_two_identities()
    print(f"No all-zero subsequence among {check_no_zero_subsequence_mod_eight()} states mod 8")
    for precision in (3, 6, 12, 24, 48, 64):
        print(f"6^{precision} divides the count at the index with {repeated_digit_witness(precision)} digits 2")
