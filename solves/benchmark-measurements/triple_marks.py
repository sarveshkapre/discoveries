"""Finite bounds for pairwise-uniform maps and independently placed three-wise marks."""
from fractions import Fraction as Q
from math import factorial, isqrt
import json

from mark_moments import M, cdf, expected_hit, integer_moments, measure


def bound(m, p):
    load = m*p
    mu = (m-1)*p
    assert 1 <= mu <= 2
    # sqrt(m) is conservatively rounded down when the bit count is odd.
    clip = 1 << ((m.bit_length()-1)//6)
    mix = sum(load**r * (2*r-1) * clip**(r-1) / (factorial(r)*isqrt(m)) for r in (1,2,3))
    tail = sum(load**r * r / (factorial(r)*clip) for r in (1,2,3))
    two = load*(11-2*mu)/24
    three = load*(80-17*mu)/162
    center = min(two,three)
    lower = center-mix-tail
    nodes = [0,2,3,m]
    w = measure(nodes,integer_moments(m,p,3))
    assert w is not None and min(w)>=0
    def witness(k):
        groups,rem = divmod(m,k)
        collision = groups*k*(k-1)+rem*(rem-1)
        sparse_chance = Q(m-1,collision)
        assert 0<=sparse_chance<=1
        sparse = expected_hit(m,groups+bool(rem),nodes,w)
        return (1-sparse_chance)*(1-w[0])+sparse_chance*sparse
    candidates = {k:witness(k) for k in (2,3)}
    upper = min(candidates.values())
    assert lower<=upper
    return lower,upper,{'load':float(load),'clip_log2':clip.bit_length()-1,
                        'covariance_error':float(mix),'truncation_error':float(tail),
                        'lower':float(lower),'upper':float(upper),'enclosure_width':float(upper-lower),
                        'best_witness_multiplicity':min(candidates,key=candidates.get)}


def study():
    p = cdf(768,2,225)
    lo,hi,rank = bound(M,p)
    below = M*cdf(768,2,224)
    assert below<Q(1,2)<lo<=hi
    assert Q(5022382640,10**10)<lo<=hi<Q(5022382642,10**10)
    rank['union_upper_at_224'] = float(below)
    brackets = {}
    for b,s in ((96,10),(144,18),(192,26),(256,37)):
        m = 1<<b
        eps = Q(1,1<<s)
        _,witness,_ = bound(m,(Q(3,2)-eps)/m)
        guarantee,_,_ = bound(m,(Q(3,2)+eps)/m)
        assert witness<Q(1,2)<guarantee
        brackets[str(b)] = {'load_half_width':str(eps),'witness_below_margin':float(Q(1,2)-witness),
                            'guarantee_above_margin':float(guarantee-Q(1,2))}
    phases = {str(load):bound(M,load/M)[2] for load in (Q(6,5),Q(8,5),Q(23,14),Q(17,10),Q(19,10))}
    assert phases['8/5']['best_witness_multiplicity']==2 and phases['17/10']['best_witness_multiplicity']==3
    return {'rank_three':rank,'critical_load_brackets':brackets,'witness_transition':phases}


if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps(study(),indent=2))
