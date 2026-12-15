#!/usr/bin/env python3
"""Stdlib-only exact arithmetic replay for theorem.md.

This verifies finite arithmetic relaxations and universal polynomial identities,
not graph semantics, external extremal theorems, or a Lean formalization.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    out = [0] * max(len(p), len(q))
    for i, x in enumerate(p):
        out[i] += x
    for i, x in enumerate(q):
        out[i] += x
    return trim(out)


def scale(p, x):
    return trim([a * x for a in p])


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return trim(out)


def shift(p, c):
    """Return coefficients of p(u+c), in increasing degree."""
    out = [0]
    for k, x in enumerate(p):
        out = add(out, [x * comb(k, j) * c ** (k-j)
                        for j in range(k+1)])
    return trim(out)


def evaluate(p, x):
    out = 0
    for a in reversed(p):
        out = out * x + a
    return out


def R(s):
    return s**4 - 8*s**3 + 20*s*s - 15*s + 6


def bounded_vectors(length, total, low, high):
    """Enumerate every nondecreasing vector with the given sum and bounds."""
    if length == 0:
        if total == 0:
            yield ()
        return
    for first in range(low, min(high, total // length) + 1):
        left = total - first
        if left > (length - 1) * high:
            continue
        for rest in bounded_vectors(length - 1, left, first, high):
            yield (first,) + rest


def moment_formula(s, D, sigma):
    excess = 2*D + sigma - 2*s
    if excess < 0 or excess > s*(D-2):
        return None
    k, q = divmod(excess, D-2)
    if k == s:
        return s*comb(D, 2)
    return k*comb(D, 2) + comb(q+2, 2) + s-k-1


def loss_by_integer_partitions(s, sigma, delta):
    losses = {}
    for j in range(3, s+1):
        q = (j-1)**2 + j*(j-1)*delta
        losses[j] = q.numerator // q.denominator

    @lru_cache(None)
    def rec(j, remaining):
        if j > s:
            return 0 if remaining == 0 else -10**9
        return max(count*losses[j] + rec(j+1, remaining-count*(j-2))
                   for count in range(remaining // (j-2) + 1))

    return rec(3, sigma)


def loss_by_dynamic_program(s, sigma, delta):
    """Independent unbounded-knapsack formulation of the same loss maximum."""
    dp = [0] + [-10**9]*sigma
    for budget in range(1, sigma+1):
        for j in range(3, min(s, budget+2)+1):
            q = (j-1)**2 + j*(j-1)*delta
            loss = q.numerator // q.denominator
            dp[budget] = max(dp[budget], dp[budget-(j-2)] + loss)
    return dp[sigma]


def finite_bases():
    expected = {
        5: ([54,45,37,30,24], [0,5,10,16,20]),
        6: ([202,185,169,154,140,127,115,104,94,78,65,55],
            [0,7,13,22,32,35,38,44,52,54,59,66]),
    }
    for s in (5, 6):
        E0 = s*s - 4*s - 1
        assert R(s) >= E0*E0 + 4
        maxima = [-1]*(E0+1)
        vectors_checked = 0
        # Exhaust all E<=E0; no monotonicity assumption enters this enumeration.
        for E in range(E0+1):
            for sigma in range(E+1):
                D = s+E-sigma+1
                local = -1
                for z in bounded_vectors(s, 2*D+sigma, 2, D):
                    vectors_checked += 1
                    local = max(local, sum(comb(x, 2) for x in z))
                formula = moment_formula(s, D, sigma)
                assert local == (-1 if formula is None else formula)
                maxima[sigma] = max(maxima[sigma], local)
        assert maxima == expected[s][0], (s, maxima)
        losses = []
        for sigma in range(E0+1):
            delta = Fraction((E0-sigma)**2 + 1, R(s)-2)
            by_partitions = loss_by_integer_partitions(s, sigma, delta)
            by_dp = loss_by_dynamic_program(s, sigma, delta)
            assert by_partitions == by_dp
            losses.append(by_partitions)
        assert losses == expected[s][1], (s, losses)
        totals = [a+b for a,b in zip(maxima, losses)]
        assert max(totals) == R(s)-2
        assert R(s) > s**3 - 6*s*s + 14*s - 6
        print({'s':s, 'r_threshold':R(s), 'incidence_vectors':vectors_checked,
               'moments':maxima, 'losses':losses, 'totals':totals})


def universal_identities():
    s = [0,1]
    E0 = [-1,-4,1]
    A = [0,-3,1]
    C = [4,-5,1]
    sigma_t = [-4,2]
    N0 = add(scale(add(mul(A,sub(A,[1])), mul(C,sub(C,[1]))),
                   Fraction(1,2)), [-2,1])
    Rp = add(N0,[2])
    assert Rp == [6,-15,20,-8,1]
    # C_s*sigma_t = (2s+1+3/(s-2))*2(s-2).
    Cs_times_sigma_t = add(mul([1,2],sigma_t),[6])
    first_endpoint = sub(
        sub(N0,add(mul(C,sub(C,[1])),[-2,1])),
        Cs_times_sigma_t)
    # 2(s-2)*(N0-F_s(E0)), clearing the only denominator.
    second_endpoint = sub(
        mul([-4,2],sub(N0,[2,2])),
        mul(E0,add(mul([-2,1],[4,5]),[6])))
    certificates = {
        'first interval endpoint':(first_endpoint,[69,95,26,2]),
        'second interval endpoint':(second_endpoint,[1180,2340,1437,378,45,2]),
        'list-bound prerequisite':(sub(sub(Rp,mul(E0,E0)),[4]),[134,61,6]),
        'final contradiction':(sub(Rp,[-6,14,-6,1]),[397,384,131,19,1]),
        'monotonicity':(sub(shift(Rp,1),Rp),[628,356,66,4]),
        'interval nonempty':(sub(E0,sigma_t),[10,8,1]),
    }
    for name,(p,expected) in certificates.items():
        actual = shift(p,7)
        assert actual == expected,(name,actual,expected)
        assert actual[0]>0 and all(x>=0 for x in actual)
        print(name+': positive coefficients at s=7+u = '+str(actual))
    for t in (5,6,7,8):
        assert evaluate(Rp,t) == R(t)
    assert R(5)==56 and R(6)==204 and R(7)==538 and R(8)==1166
    assert R(5)<R(6)<R(7)
    assert Fraction(2)-Fraction(3,2)>0
    print('universal polynomial certificates PASS')


if __name__ == '__main__':
    finite_bases()
    universal_identities()
    print('PASS: arithmetic only; graph theorem still requires mathematical review.')
