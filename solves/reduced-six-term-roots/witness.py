"""Reconstruct the reduced polynomial and certify five distinct positive roots."""
from fractions import Fraction as F
from math import prod


def weight(e):
    return (1 + e) * prod(18 + i - e for i in (0, 1, 2))


def quotient(i, j):
    return F(weight(i), weight(j))


def evaluate(coefficients, x):
    value = F(0)
    for coefficient in reversed(coefficients):
        value = value * x + coefficient
    return value


def remainder(a, b):
    a = a.copy()
    while len(a) >= len(b):
        shift = len(a) - len(b)
        factor = a[-1] / b[-1]
        for j, coefficient in enumerate(b):
            a[j + shift] -= factor * coefficient
        while a and a[-1] == 0:
            a.pop()
    return a


def variations(values):
    signs = [x > 0 for x in values if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))


k, H = F(9, 5), F(1, 114)
terms = [quotient(0, 1), -k, quotient(2, 1), -H*quotient(15, 16), H*k, -H*quotient(17, 16)]
scaled = [19380 * c for c in terms]
assert scaled == [11400, -34884, 24480, -400, 306, -45]
polynomial = [F(0)] * 18
for e, c in zip([0, 1, 2, 15, 16, 17], scaled):
    polynomial[e] = c
points = [F(1, 8), F(3, 4), F(6, 5), F(3, 2), F(3), F(8)]
values = [evaluate(polynomial, x) for x in points]
assert all(values) and variations(values) == 5 and variations(scaled) == 5
sequence = [polynomial, [i*c for i,c in enumerate(polynomial) if i > 0]]
while rem := remainder(sequence[-2], sequence[-1]):
    sequence.append([-c / abs(rem[-1]) for c in rem])
assert len(sequence[-1]) == 1
at_zero = variations([p[0] for p in sequence])
at_infinity = variations([p[-1] for p in sequence])
assert (at_zero, at_infinity) == (6, 1)
print('Recovered all six exact coefficients with a=15, b=3, k=9/5 and normalized H=1/114.')
print('Six nonzero alternating endpoint values and five coefficient sign changes.')
print('Sturm variations at zero and positive infinity: 6 and 1. Exactly five distinct positive roots.')
