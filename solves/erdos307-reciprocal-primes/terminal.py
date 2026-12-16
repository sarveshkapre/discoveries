#!/usr/bin/env python3
"""Independent exact checker for the eight pair-sector QR candidates.

This file does not reproduce the exhaustive search.  It reconstructs the
eight supports emitted by the direct and signature enumerators and checks
their exact reciprocal mass, the two necessary square expressions, and the
first failed full-support quadratic-residue condition.
"""

from fractions import Fraction
from math import isqrt, prod


CANDIDATES = (
    ("0000000000003b5bffffffffffff", 353, 12_361_793, 107),
    ("000000000000467fffffffffffff", 523, 4_380_461, 109),
    ("00000000000125fcffffffffffff", 347, 907, 107),
    ("0000000000021eadffffffffffff", 347, 1_303, 113),
    ("000000000002913fffffffffffff", 373, 7_433, 107),
    ("000000000008117fffffffffffff", 587, 809, 109),
    ("00000000001140fbffffffffffff", 419, 569, 107),
    ("000000000021ac59ffffffffffff", 353, 389, 107),
)


def primes_through(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for prime in range(2, isqrt(limit) + 1):
        if sieve[prime]:
            start = prime * prime
            sieve[start::prime] = b"\x00" * (((limit - start) // prime) + 1)
    return [value for value, prime in enumerate(sieve) if prime]


def cofactor_sum(values: list[int]) -> tuple[int, int]:
    product = prod(values)
    return product, sum(product // value for value in values)


def is_square(value: int) -> bool:
    if value < 0:
        return False
    root = isqrt(value)
    return root * root == value


def first_qr_failure(values: list[int]) -> int:
    for modulus in values:
        if modulus == 2:
            continue
        cofactor = prod(value for value in values if value != modulus)
        if pow(cofactor, (modulus - 1) // 2, modulus) != 1:
            return modulus
    return 0


def main() -> None:
    base_primes = primes_through(601)
    assert len(base_primes) == 110 and base_primes[-1] == 601

    for mask_hex, q, p, expected_failure in CANDIDATES:
        mask = int(mask_hex, 16)
        base = [prime for index, prime in enumerate(base_primes) if mask >> index & 1]
        support = base + [q, p]
        assert len(base) == 58 and len(support) == 60
        assert len(set(support)) == 60 and base[-1] < q < p
        assert sum((Fraction(1, value) for value in support), Fraction()) > 2

        assert sum((Fraction(1, v) for v in support[:-1]), Fraction()) < 2
        for prime in (q,p):
            assert all(prime % v for v in range(2,isqrt(prime)+1))
        product, derivative = cofactor_sum(support)
        plus = derivative + 2 * product
        minus = derivative - 2 * product
        failure = first_qr_failure(support)

        assert failure == expected_failure
        assert not is_square(plus)
        assert not is_square(minus)
        print(
            f"candidate {mask_hex}:{q}:{p} qr_failure={failure} "
            f"plus_square={is_square(plus)} minus_square={is_square(minus)}"
        )

    print("CHECKED: all eight enumerator candidates fail necessary conditions")


if __name__ == "__main__":
    main()
