"""Check the root orders that remain after all numerator cancellations."""
from math import lcm


def poles(r, odd):
    factors = [4, r-1, 2, *range(2, 2*r, 2)]
    if odd:
        factors.append(r+1)
    # 1-t^f vanishes exactly at the roots whose order divides f.
    # 1+t^(r+1) vanishes exactly when the order divides 2(r+1)
    # and does not divide r+1. Every such zero has multiplicity one.
    for order in range(1, max(factors)+1):
        multiplicity = sum(f % order == 0 for f in factors)
        if not odd and 2*(r+1) % order == 0 and (r+1) % order:
            multiplicity -= 1
        if multiplicity > 0:
            yield order, multiplicity


if __name__ == "__main__":
    count = 0
    for r in range(4, 302, 2):
        for odd in (False, True):
            data = dict(poles(r, odd))
            period = lcm(*data)
            assert period == 2*lcm(*range(1, r), r+1 if odd else 1)
            assert max(data.values())-1 == r+1+odd
            if r <= 8:
                print("strength", r-2+odd, "period", period)
            count += 1
    print(count, "degree and period checks passed.")
