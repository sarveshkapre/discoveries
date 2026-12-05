"""Check the greedy digit and exact tail against the published prefix."""

from fractions import Fraction


PUBLISHED = [
    2,
    2,
    10,
    260,
    703300,
    128651592765800,
    11640481755119007104771565805489000,
    17432395734015190050301181934013684788461125501100342391858949624062957005321114000,
]


def verify(length: int) -> None:
    previous_q, q = 1, 2
    digits = [2]
    term = total = Fraction(1, 2)
    for _ in range(1, length):
        digit = previous_q * q
        assert 1 / (digit - 1 + term) >= 1 - total > 1 / (digit + term)
        term = 1 / (digit + term)
        total += term
        previous_q, q = q, digit * q + previous_q
        assert 1 - total == Fraction(1, previous_q * q)
        digits.append(digit)
    assert digits[: len(PUBLISHED)] == PUBLISHED
    assert 10**82 <= digits[7] < 10**83
    assert 10**198 <= digits[8] < 10**199
    print("The eighth term has 83 decimal digits and the ninth has 199.")
    print(f"Matched {len(PUBLISHED)} published terms and verified {length} greedy digits.")


if __name__ == "__main__":
    verify(16)
