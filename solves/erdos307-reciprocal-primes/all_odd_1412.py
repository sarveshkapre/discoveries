#!/usr/bin/env python3
"""Exact certificate excluding 1412-prime all-odd supports for Erdos #307."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from math import isqrt


K = 1412
CERTIFICATE = Path(__file__).with_name("all_odd_1412_certificate.txt")


def primes_up_to(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for prime in range(2, isqrt(limit) + 1):
        if sieve[prime]:
            sieve[prime * prime : limit + 1 : prime] = b"\x00" * (
                (limit - prime * prime) // prime + 1
            )
    return [value for value, is_prime in enumerate(sieve) if is_prime]


def is_nonresidue(numerator: int, prime: int) -> bool:
    residue = pow(numerator % prime, (prime - 1) // 2, prime)
    if residue not in (1, prime - 1):
        raise AssertionError("Legendre symbol received a multiple of its modulus")
    return residue == prime - 1


def build_instance() -> tuple[list[int], list[int], int, int, Fraction]:
    odd_primes = [prime for prime in primes_up_to(16_000) if prime != 2]
    base = odd_primes[:K]
    mass = sum((Fraction(1, prime) for prime in base), Fraction())
    assert sum((Fraction(1, prime) for prime in base[:-1]), Fraction()) < 2 < mass

    next_prime = odd_primes[K]
    forced = [
        prime
        for prime in base
        if mass - Fraction(1, prime) + Fraction(1, next_prime) < 2
    ]
    assert forced == base[:1174]
    tail_size = K - len(forced)
    assert tail_size == 238

    forced_mass = sum((Fraction(1, prime) for prime in forced), Fraction())
    target_tail_mass = 2 - forced_mass
    best_first_237 = sum(
        (Fraction(1, prime) for prime in odd_primes[len(forced) : K - 1]),
        Fraction(),
    )
    required_last_reciprocal = target_tail_mass - best_first_237
    assert required_last_reciprocal > 0
    maximum_tail_prime = int(1 / required_last_reciprocal)
    assert maximum_tail_prime == 15592

    optional = [
        prime
        for prime in odd_primes[len(forced) :]
        if prime <= maximum_tail_prime
    ]
    assert len(optional) == 643
    assert optional[0] == 9491 and optional[-1] == 15583
    return forced, optional, tail_size, maximum_tail_prime, mass - 2


def row_for_prime(prime: int, forced: list[int], optional: list[int]) -> tuple[int, int]:
    mask = 0
    for index, tail_prime in enumerate(optional):
        if is_nonresidue(tail_prime, prime):
            mask |= 1 << index
    rhs = 0
    for core_prime in forced:
        if core_prime != prime and is_nonresidue(core_prime, prime):
            rhs ^= 1
    return mask, rhs


def load_certificate() -> list[int]:
    tokens: list[str] = []
    for line in CERTIFICATE.read_text().splitlines():
        if not line.startswith("#"):
            tokens.extend(line.split())
    return [int(token) for token in tokens]


def verify_xor_certificate(forced: list[int], optional: list[int]) -> int:
    certificate = load_certificate()
    assert len(certificate) == 326
    assert len(set(certificate)) == len(certificate)
    assert set(certificate) <= set(forced)

    left = 0
    right = 0
    for prime in certificate:
        mask, rhs = row_for_prime(prime, forced, optional)
        left ^= mask
        right ^= rhs
    assert left == 0 and right == 1
    return len(certificate)


def independently_eliminate(forced: list[int], optional: list[int]) -> tuple[int, int]:
    pivots: dict[int, tuple[int, int]] = {}
    for row_index, prime in enumerate(forced):
        mask, rhs = row_for_prime(prime, forced, optional)
        while mask:
            pivot = mask.bit_length() - 1
            if pivot in pivots:
                pivot_mask, pivot_rhs = pivots[pivot]
                mask ^= pivot_mask
                rhs ^= pivot_rhs
            else:
                pivots[pivot] = (mask, rhs)
                break
        else:
            if rhs:
                return len(pivots), row_index
    raise AssertionError("quadratic-residue system unexpectedly consistent")


def main() -> None:
    forced, optional, tail_size, maximum_tail_prime, slack = build_instance()
    certificate_size = verify_xor_certificate(forced, optional)
    rank, inconsistent_row = independently_eliminate(forced, optional)
    assert rank == 642 and inconsistent_row == 643 and forced[inconsistent_row] == 4793

    print("all-odd support size:", K)
    print("reciprocal slack above 2:", float(slack))
    print("forced odd primes:", len(forced), "through", forced[-1])
    print("tail choice:", tail_size, "from", len(optional), "primes through", maximum_tail_prime)
    print("QR system rank before contradiction:", rank)
    print("inconsistent forced-prime equation:", forced[inconsistent_row])
    print("explicit XOR certificate rows:", certificate_size)
    print("VERIFIED: no 1412-prime all-odd support passes the necessary QR filter")


if __name__ == "__main__":
    main()
