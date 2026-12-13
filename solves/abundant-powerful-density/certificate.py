"""Generate certified integer weights and tail bounds for the abundance density."""

import argparse
from collections import defaultdict
from fractions import Fraction
from math import isqrt
from pathlib import Path

CUTOFF = 20_000
TAIL_END = 2_000_000
LOG_SCALE = 1_000_000
WEIGHT = 1 << 60
LOG_PRECISION = 1 << 80


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def primes_through(n):
    sieve = bytearray(b"\1") * (n + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p :: p] = b"\0" * ((n - p * p) // p + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def log_interval(numerator, denominator):
    """Return integer bounds for LOG_PRECISION * log(numerator/denominator)."""
    q = LOG_PRECISION
    assert denominator <= numerator <= 2 * denominator
    w_num = numerator - denominator
    w_den = numerator + denominator
    w_lower = q * w_num // w_den
    w_upper = ceil_div(q * w_num, w_den)
    square_lower = w_lower * w_lower // q
    square_upper = ceil_div(w_upper * w_upper, q)
    t_lower, t_upper = w_lower, w_upper
    result_lower, result_upper = 0, 0
    for k in range(20):
        result_lower += 2 * t_lower // (2 * k + 1)
        result_upper += ceil_div(2 * t_upper, 2 * k + 1)
        t_lower = t_lower * square_lower // q
        t_upper = ceil_div(t_upper * square_upper, q)
    # The omitted tail is at most 2*w^41/(41*(1-w^2)) <= w^41.
    return result_lower, result_upper + t_upper


def prime_weights(p):
    """Round probabilities down and logarithm shifts outward."""
    sqrt_lower = isqrt(p * LOG_PRECISION**2)
    beta_lo = Fraction(LOG_PRECISION, p * (sqrt_lower + 1))
    beta_hi = Fraction(LOG_PRECISION, p * sqrt_lower)
    rho = Fraction(p - 1, p) / (1 + beta_hi)
    lower, upper = defaultdict(int), defaultdict(int)
    pk, k = 1, 0
    while pk < (1 << 55):
        even_weight = rho / pk
        for flag, weight in ((0, even_weight), (1, even_weight * beta_lo)):
            e = 2 * k + 3 * flag
            pe = p**e
            log_lo, log_hi = log_interval(p * pe - 1, (p - 1) * pe)
            q = weight.numerator * WEIGHT // weight.denominator
            lower[log_lo * LOG_SCALE // LOG_PRECISION] += q
            upper[ceil_div(log_hi * LOG_SCALE, LOG_PRECISION)] += q
        pk *= p
        k += 1
    assert sum(lower.values()) == sum(upper.values()) <= WEIGHT
    return lower, upper


def mean_tail_is_bounded(primes):
    # Inclusion probability for p is at most p^-1 + p^-3/2 and p's contribution
    # to the log is at most 1/(p-1).
    u = 10**24
    total = 0
    for p in primes:
        if p <= CUTOFF:
            continue
        s = isqrt(p)
        total += ceil_div(u * (s + 1), s * p * (p - 1))
    s = isqrt(TAIL_END + 1)
    total += ceil_div(u * (s + 1), s * TAIL_END)
    assert total <= 6 * u // 1_000_000
    return total


def tail_success_fraction(log_floor):
    """Return a lower weight for the tail staying strictly below a given deficit."""
    # If the log deficit is w / LOG_SCALE, Markov gives at most 6 / w.
    # For b in 2,4,8,16, take lambda=CUTOFF*log(b). The chord bound on each
    # term gives E exp(lambda*tail) <= exp((b-1)*CUTOFF*0.000006).
    # The listed coefficient dominates this exponential, and ratio^8 >= 1/b.
    constants = [
        (2, Fraction(6, 5), Fraction(23, 25)),
        (4, Fraction(3, 2), Fraction(27, 32)),
        (8, Fraction(5, 2), Fraction(31, 40)),
        (16, Fraction(13, 2), Fraction(71, 100)),
    ]
    upper_tables = []
    for base, coefficient, ratio in constants:
        assert ratio**8 * base >= 1
        x = Fraction(3 * (base - 1), 25)
        term, series = Fraction(1), Fraction(1)
        for i in range(1, 13):
            term *= x / i
            series += term
        tail = term * x / 13 / (1 - x / 14)
        assert series + tail <= coefficient
        upper_tables.append([
            ceil_div(WEIGHT * v.numerator, v.denominator)
            for v in (coefficient * ratio**m for m in range(257))
        ])
    yield 0
    for w in range(1, log_floor + 1):
        markov = ceil_div(6 * WEIGHT, w)
        m = min(256, (8 * CUTOFF * w) // LOG_SCALE)
        bound = min(WEIGHT, markov, *(table[m] for table in upper_tables))
        yield WEIGHT - bound


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    primes = primes_through(TAIL_END)
    bound = mean_tail_is_bounded(primes)

    log_lo, log_hi = log_interval(2, 1)
    log_floor = log_lo * LOG_SCALE // LOG_PRECISION
    assert log_floor * LOG_PRECISION < log_lo * LOG_SCALE
    assert log_hi * LOG_SCALE < (log_floor + 1) * LOG_PRECISION
    laws = [prime_weights(p) for p in primes if p <= CUTOFF]

    with args.output.open("w") as stream:
        print(log_floor, WEIGHT, len(laws), file=stream)
        for pair in laws:
            for law in pair:
                print(len(law), *(t for entry in sorted(law.items()) for t in entry), file=stream)
        for low in tail_success_fraction(log_floor):
            print(low, file=stream)
    print("Tail expectation upper numerator at scale 10^24:", bound)


if __name__ == "__main__":
    main()
