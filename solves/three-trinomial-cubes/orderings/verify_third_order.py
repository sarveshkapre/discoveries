"""Replay the unbounded exponent-order proof with Python's integer arithmetic."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import factorial, prod

SUPPORT = (0, 21, 22, 3, 18, 19, 6, 15, 16)
CUBIC = tuple(combinations_with_replacement(range(3), 3))
TERMS = tuple(tuple(3*cube+j for j in t) for cube in range(3) for t in CUBIC)
MULT = tuple(6 // prod(factorial(t.count(i)) for i in range(3)) for t in CUBIC)
PAIRS = ((0, 2, 4), (3, 6, 7))
RATIOS = ((0, 7, 2, 3), (4, 3, 2, 6))
BASIS = tuple(tuple(int(i == j) for j in range(5)) for i in range(5))


def expanded(x, terms):
    return [sum(x[i] for i in term) for term in terms]


def check_order_and_signs():
    powers = expanded(SUPPORT, TERMS)
    assert len(set(powers)) == 30
    order = sorted(range(30), key=powers.__getitem__)
    reflected = [max(SUPPORT)-x for start in (0, 3, 6)
                 for x in SUPPORT[start:start+3][::-1]]
    # Subtract the first exponent of the selected (third) cube.
    base = reflected[6]
    reflected = [v-base for v in reflected]
    _, s, t = reflected[6:]
    assert t > 3*s > 0
    for start in (0, 3):
        a, b, c = reflected[start:start+3]
        # Each comparison is between two expanded monomials. Thus the
        # comparisons persist under every change preserving the strict order.
        assert 3*b < 0 and 2*a+c > 3*s and 2*b+c < t and a+2*c > 2*t+s
    # Reflection reverses each input triple, and cubic monomial labels follow.
    reverse = [CUBIC.index(tuple(sorted(2-j for j in term))) for term in CUBIC]
    original_rows = [tuple(20+reverse[i] for i in row[::-1]) for row in PAIRS]
    assert set(original_rows) == {(24, 25, 29), (23, 26, 27)}
    candidates = []
    for mask in range(512):
        signs = [(-1)**sum((mask >> i) & 1 for i in term) for term in TERMS]
        changes = sum(signs[a] != signs[b] for a,b in zip(order,order[1:]))
        if changes < 28:
            continue
        candidates.append(mask)
        for row in original_rows:
            projected = [signs[i] * prod(1 if powers[i] > powers[j] else -1
                                         for j in range(30) if j not in row) for i in row]
            assert projected[0] == -projected[1] == projected[2]
    assert candidates == [154, 357]
    print("512 sign assignments checked; both 28-change assignments have alternating projections.")


def nodes(v):
    s, x, y, z, w = v
    t = 3*s + 2*x + y + w
    # b3, a3, c3 are three times B, A, C in the proof.
    b3 = z + x + 2*y + s
    a3 = b3 + 3*x
    c3 = 2*b3 - 3*y
    return expanded((0,3*s,3*t), CUBIC), expanded((-a3,-b3,3*t+c3), CUBIC)


def multiply_by_linear(poly, form):
    result = defaultdict(int)
    for j, value in enumerate(form):
        if value == 0:
            continue
        for powers, coef in poly.items():
            new = list(powers)
            new[j] += 1
            result[tuple(new)] += value*coef
    return result


def height_product(indices, external):
    # Each difference is homogeneous linear. Evaluation at each unit vector
    # gives its coefficients and proves its sign over the whole orthant.
    basis_nodes = [nodes(v) for v in BASIS]
    poly = {(0,)*5: 1 if external else prod(MULT[i] for i in indices)}
    for i in indices:
        for j in range(10):
            if not external and i == j:
                continue
            form = [selected[i] - (other if external else selected)[j]
                    for selected,other in basis_nodes]
            assert any(form) and (min(form) >= 0 or max(form) <= 0)
            poly = multiply_by_linear(poly, [abs(v) for v in form])
    return poly


def verify():
    check_order_and_signs()
    for s,t in ((1,0),(0,1)):
        # Identities linear in the formal variables s,t.
        weights = ((s,-s-t,t), (t-s,-t,s))
        for coord in range(3):
            assert sum(w*CUBIC[i].count(coord) for row,ws in zip(PAIRS,weights)
                       for i,w in zip(row,ws)) == 0
    for external in (False, True):
        for index,(a,b,c,d) in enumerate(RATIOS):
            difference = Counter(height_product((a,b), external))
            difference.subtract(height_product((c,d), external))
            assert min(difference.values()) >= 0
            positive = sum(n > 0 for n in difference.values())
            assert positive == (8545 if external else 455)
            kind = "other cube" if external else "selected cube"
            print(f"{kind}, ratio {index+1}: {positive} positive coefficients, zero negative.")
    print("Both height ratios exceed 1 throughout the strict ordering.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
