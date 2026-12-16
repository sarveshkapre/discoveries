"""Independent bit-parallel simulation of diagnostic coverage for signed public operands."""
from collections import Counter
from itertools import product
import json
from random import Random


def unresolved_mask(first, second, n):
    unseen = 0
    # Only an even overlap can sum to zero. Opposite coefficient signs
    # give one differing bit in two aligned, oppositely oriented substrings.
    for h in range(2,n,2):
        mask = (1<<h)-1
        mismatches = ((first ^ (second>>(n-h))) & mask).bit_count()
        if mismatches*2 == h:
            unseen |= 1<<(h//2-1)
    return unseen


def check():
    from polynomial_diagnostics import high_coefficients
    for a,b in product(range(64),repeat=2):
        x = [1-2*((a>>(5-i))&1) for i in range(6)]
        y = [1-2*((b>>i)&1) for i in range(6)]
        coeff = high_coefficients(x,y,11)
        expected = sum(1<<(h//2-1) for h in (2,4) if coeff[5-h]==0)
        assert unresolved_mask(a,b,6) == expected
    rng = Random(202611295)
    count = Counter()
    n, repetitions, suites = 256, 6, 8192
    for _ in range(suites):
        missing = (1<<((n-1)//2))-1
        for r in range(1,repetitions+1):
            missing &= unresolved_mask(rng.getrandbits(n),rng.getrandbits(n),n)
            count[r] += missing == 0
    return {'suites':suites,'degree':n,'seed':202611295,'all_rules_separated_by_round':dict(count)}


if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps(check(),indent=2))
