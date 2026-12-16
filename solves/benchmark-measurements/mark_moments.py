"""Sharp finite moment bounds for seed-image hits under limited-independent marks."""
from fractions import Fraction as Q
from math import prod
from math import comb

M=2**256


def cdf(n,eta,h):
    z=Q(comb(2*eta,eta),2**(2*eta))
    term=z**n
    value=term
    for j in range(1,h+1):
        term*=Q(n-j+1,j)*(1-z)/z
        value+=term
    return value


def prob_at_image(m,d,j):
    if j>m-d:
        return Q(1)
    return 1-Q(prod(range(m-d-j+1,m-d+1)),prod(range(m-j+1,m+1)))


def expected_hit(m,d,nodes,weights):
    return sum(w*prob_at_image(m,d,j) for j,w in zip(nodes,weights))


def integer_moments(m, p, order):
    """Return ordinary moments of Bin(m,p) over a single integer denominator."""
    denom = p.denominator**order
    falling = [denom]
    for k in range(1, order+1):
        falling.append(falling[-1] // p.denominator * (m-k+1)*p.numerator)
    stirling = [1]
    raw = [denom]
    for _ in range(order):
        stirling = [i*v+w for i,(v,w) in enumerate(zip(stirling+[0],[0]+stirling))]
        raw.append(sum(a*b for a,b in zip(stirling,falling)))
    return raw


def polynomial(roots):
    coefficients = [1]
    for root in roots:
        coefficients = [a-root*b for a,b in zip([0]+coefficients,coefficients+[0])]
    return coefficients


def measure(nodes, raw):
    weights = []
    for node in nodes:
        others = [x for x in nodes if x != node]
        denominator = prod(node-x for x in others)
        numerator = sum(a*b for a,b in zip(polynomial(others),raw))
        if numerator*denominator < 0:
            return None
        weights.append(Q(numerator, denominator*raw[0]))
    assert all(sum(w*x**i for x,w in zip(nodes,weights)) == Q(y,raw[0])
               for i,y in enumerate(raw))
    return weights
