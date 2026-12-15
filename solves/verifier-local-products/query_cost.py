"""Test the equal-budget bound on small adaptive searches without extra queries.
All oracle averages, joint scores and decision-tree optima are rational.
Logarithms in the final comparison use 65 decimal digits.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from random import Random
from collections import Counter

def dec(x):
    return Decimal(x.numerator)/Decimal(x.denominator)


def case(seed, degree, prefix, batch):
    r = Random(seed)
    domain = tuple(range(5))
    prior = tuple(F(r.randrange(1,4),4) for _ in domain)
    groups = range(2)
    labels = range(4)
    # Each family has a singleton option. For higher overlap we score the
    # square of a rational base so the half-weighted product stays rational.
    sets, values = {}, {}
    for j,i in product(groups,labels):
        s = tuple(sorted(r.sample(domain,2))) if i else (j,)
        sets[j,i] = frozenset(s)
        values[j,i] = {bits:F(r.randint(0,4),4) for bits in product((0,1),repeat=len(s))}
    legal = [(a,b) for a,b in product(labels,repeat=2)
             if degree==2 or sets[0,a].isdisjoint(sets[1,b])]
    assert legal
    def extensions(indices):
        for bits in product((0,1),repeat=len(indices)):
            a = dict(zip(indices,bits))
            yield a,prod((prior[x] if y else 1-prior[x] for x,y in a.items()),start=F(1))
    def observed(d):
        return tuple(sorted(d.items()))

    @cache
    def averages(observation):
        d = dict(observation)
        scores = Counter()
        joint = Counter()
        for extra,prob in extensions([x for x in domain if x not in d]):
            table = d|extra
            base = {k:values[k][tuple(table[x] for x in sorted(s))] for k,s in sets.items()}
            for k in base:
                scores[k] += prob*base[k]**degree
            for a,b in legal:
                joint[a,b] += prob*base[0,a]*base[1,b]
        # Finner applies to the unqueried coordinates at every actual leaf.
        for (a,b),v in joint.items():
            assert v**degree <= scores[0,a]*scores[1,b]
        return scores,joint

    @cache
    def optimum(j,obs):
        d=dict(obs)
        if len(d)==prefix+batch:
            return max(averages(obs)[0][j,i] for i in labels)
        return max(sum(pr*optimum(j,observed(d|bit)) for bit,pr in extensions([x]))
                   for x in domain if x not in d)

    # The last batch is fixed once a prefix is reached. Choose the best
    # permitted output using only the bits actually observed.
    mass,final = {},{}
    def build(obs,rem):
        d=dict(obs)
        fresh=[x for x in domain if x not in d]
        if rem:
            x=r.choice(fresh)
            final[obs]=x
            mass[obs]=sum(p*build(observed(d|z),rem-1) for z,p in extensions([x]))
        else:
            tail=r.sample(fresh,batch)
            final[obs]=[(observed(d|z),p) for z,p in extensions(tail)]
            mass[obs]=sum(p*max(averages(o)[1].values()) for o,p in final[obs])
        return mass[obs]
    delta=build((),prefix)
    if not delta:
        return 0
    eta=[optimum(j,()) for j in groups]
    assert all(0<v<=1 for v in eta)

    def test(stop):
        beta=[F(0),F(0)]
        drift=F(0)
        total=F(0)
        def visit(obs,prob,rates):
            nonlocal drift,total
            d=dict(obs)
            if len(d)<stop:
                x=final[obs]
                posterior=F(0)
                for choice,p in extensions([x]):
                    o=observed(d|choice)
                    mu=p*mass[o]/mass[obs]
                    posterior+=mu
                    if mu:
                        visit(o,prob*mu,rates|{x:p/mu})
                assert posterior==1
                return
            if len(d)==prefix:
                leaves=final[obs]
            else:
                leaves=[(obs,F(1))]
            gain=sum(p*max(averages(o)[1].values()) for o,p in leaves)
            assert prod(rates.values())*gain==delta
            drift+=prob*sum(v-1 for v in rates.values())
            total+=prob
            factor={k:prod((min(1,rates[x]) for x in sets[k] if x in rates),start=F(1))
                    for k in sets}
            b=[sum(p*max(factor[j,i]*averages(o)[0][j,i] for i in labels)
                   for o,p in leaves) for j in groups]
            # Exact finite BKR check when a nonempty batch is left.
            left=sum(p*max(averages(o)[1][a,u]**degree*factor[0,a]*factor[1,u]
                          for a,u in legal) for o,p in leaves)
            assert left<=prod(b)
            assert gain**degree*min(factor[0,a]*factor[1,u] for a,u in legal)<=prod(b)
            for j in groups:
                beta[j]+=prob*b[j]
        visit((),F(1),{})
        assert total==1 and drift<=0
        assert all(0<beta[j]<=eta[j] for j in groups)
        limit=sum(dec(b).ln() for b in beta)/degree + stop/Decimal(1).exp()
        assert dec(delta).ln()<=limit+Decimal('1e-49')
        if stop==0:
            assert delta**degree<=prod(eta)

    # The full tree uses exactly prefix+batch queries. For disjoint supports
    # one can charge only the prefix and process the batch using functional BKR.
    def expand(obs):
        d=dict(obs)
        if len(d)<prefix:
            x=final[obs]
            for c,p in extensions([x]):
                expand(observed(d|c))
        elif len(d)<prefix+batch:
            # On a given batch, materialize the same previously fixed coordinates
            # in a canonical order. Averages at its leaves already exist.
            if len(d)==prefix:
                rest=sorted(set(dict(final[obs][0][0]))-d.keys())
                def descend(o,remaining):
                    if not remaining:
                        mass[o]=max(averages(o)[1].values())
                        return mass[o]
                    x=remaining[0]
                    final[o]=x
                    value=sum(p*descend(observed(dict(o)|c),remaining[1:])
                              for c,p in extensions([x]))
                    mass[o]=value
                    return value
                assert descend(obs,rest)==sum(p*max(averages(o)[1].values())
                                              for o,p in fixed[obs])
    if degree==1 and batch:
        test(prefix)
    fixed=dict(final)
    if batch:
        expand(())
    test(prefix+batch)
    return 1


if __name__=='__main__':
    with localcontext() as ctx:
        ctx.prec=65
        for degree in (1,2):
            for pre,tail in ((0,0),(0,2),(1,2),(2,1),(3,0)):
                good=sum(case(10000*degree+1000*pre+100*tail+i,degree,pre,tail) for i in range(12))
                print('load denominator',degree,'prefix',pre,'batch',tail,'positive cases',good,'of 12')
