"""Replay the rational certificates for OEIS A225127 and A225132."""

from fractions import Fraction as Q
from math import isqrt


def nonprimes(count):
    values = [1]
    candidate = 4
    while len(values) < count:
        if any(candidate % d == 0 for d in range(2, isqrt(candidate) + 1)):
            values.append(candidate)
        candidate += 1
    return values


def verify(label, values, sample, coarse, endpoints, p, envelope, growth,
           tail_factor, finite_bound, tail_bound):
    """Use exact fractions up to the truncation and geometric majorants beyond it."""
    inverse = [1]
    for n in range(1, len(sample)):
        inverse.append(-sum(values[j] * inverse[n - j] for j in range(1, n + 1)))
    if values[0] != 1 or inverse != sample:
        raise ValueError(f"{label}: inverse coefficients disagree with the sequence")

    lo, hi = coarse
    left, right = endpoints
    weight = Q(101, 100)
    if not (0 < lo < left < right < hi and growth * hi * weight < 1):
        raise ValueError(f"{label}: root or convergence interval mismatch")
    signed = [(-1)**j * value for j, value in enumerate(values)]
    for x, sign in [(left, 1), (right, -1)]:
        partial = sum(c * x**j for j, c in enumerate(signed))
        error = envelope * (growth * x)**len(values) / (1 - growth * x)
        if sign * partial <= error:
            raise ValueError(f"{label}: endpoint sign undetermined")

    lower = upper = finite = Q(0)
    for n in range(16):
        c = sum(p[j] * signed[n - j] for j in range(min(len(p), n + 1)))
        ends = (c * lo**n, c * hi**n)
        lower += min(ends)
        upper += max(ends)
        if n:
            finite += max(abs(lower), abs(upper)) * weight**n
    ratio = growth * hi * weight
    tail = tail_factor * hi * ratio**16 / ((1 - growth * hi) * (1 - ratio))
    if not (finite < finite_bound and tail < tail_bound and finite_bound + tail_bound <= Q(1, 2)):
        raise ValueError(f"{label}: weighted coefficient bound failed")
    print(f"{label}: {len(sample)} inverse terms, {len(values)}-term endpoint signs, "
          f"finite norm < {finite_bound}, tail norm < {tail_bound}")


def main():
    verify("A225127", nonprimes(96),
           [1, -4, 10, -24, 59, -146, 360, -886, 2182, -5376],
           (Q(40594, 100000), Q(40595, 100000)),
           (Q(10**16, 24633754095588890), Q(10**16, 24633754095588889)),
           (1, Q(3, 2)), 4, Q(3, 2), 12, Q(1, 4), Q(1, 8))
    p = (1, -Q(2, 5), -Q(2, 5), Q(3, 5))
    verify("A225132", [(j + 1).bit_count() % 2 for j in range(128)],
           [1, -1, 1, -2, 3, -4, 5, -8, 12, -16],
           (Q(71165, 100000), Q(71166, 100000)),
           (Q(10**12, 1405177106053), Q(10**12, 1405177106052)),
           p, 1, 1, sum(map(abs, p)), Q(1, 3), Q(1, 9))


if __name__ == "__main__":
    main()
