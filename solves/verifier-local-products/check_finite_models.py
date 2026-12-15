#!/usr/bin/env python3
"""Finite falsification checks for the weighted disjoint-product derivation.

All tree probabilities, score values, tilts, likelihood ratios, maximal-coupling
kernels, and drift expectations use exact Fraction arithmetic. Decimal is used
only to inspect inequalities involving exp/log. These finite checks supplement,
and do not replace, the general proof in the accompanying paper.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from random import Random
import json
from decimal import Decimal, localcontext


@dataclass
class Candidate:
    support: tuple
    base_scores: dict

    def base(self, assignment):
        return self.base_scores[tuple(assignment[x] for x in self.support)]


@dataclass
class Node:
    query: int | None = None
    children: tuple | None = None
    candidates: tuple | None = None
    assignment: dict | None = None
    h: F | None = None
    leaf_id: int | None = None


def dec(x):
    if isinstance(x, F):
        return Decimal(x.numerator) / Decimal(x.denominator)
    return Decimal(x)


def phi(c):
    c = dec(c)
    if c == 1:
        return Decimal(1)
    return c + (1-c) * (1-c).ln()


def make_case(seed, degree, binary, domain=7, t=3, k=2, q=2):
    rng = Random(seed)
    p = tuple(F(rng.choice((1,2,3)),4) for _ in range(domain))
    leaves = []

    def reveal(assignment, candidates):
        missing = sorted(set().union(*(set(c.support) for c in candidates)) - assignment.keys())
        if not missing:
            leaf = Node(candidates=candidates, assignment=dict(assignment), leaf_id=len(leaves))
            leaves.append(leaf)
            return leaf
        x = missing[0]
        children = tuple(reveal(assignment | {x:y}, candidates) for y in (0,1))
        return Node(query=x, children=children)

    def search(assignment, depth):
        if depth < q:
            x = rng.choice([x for x in range(domain) if x not in assignment])
            children = tuple(search(assignment | {x:y}, depth+1) for y in (0,1))
            return Node(query=x, children=children)
        loads = [0] * domain
        candidates = []
        for _ in range(t):
            available = [x for x in range(domain) if loads[x] < degree]
            support = tuple(sorted(rng.sample(available, k)))
            for x in support:
                loads[x] += 1
            choices = (F(0),F(1)) if binary else tuple(F(v,4) for v in range(5))
            scores = {bits:rng.choice(choices) for bits in product((0,1), repeat=k)}
            candidates.append(Candidate(support,scores))
        return reveal(assignment,tuple(candidates))

    root = search({},0)

    def populate(node):
        if node.query is None:
            node.h = prod((c.base(node.assignment) for c in node.candidates),start=F(1))
        else:
            x = node.query
            node.h = (1-p[x])*populate(node.children[0]) + p[x]*populate(node.children[1])
        return node.h

    populate(root)
    return root,p,leaves


def maximal_kernel(p,mu):
    diagonal = [min(p[y],mu[y]) for y in (0,1)]
    r = [p[y]-diagonal[y] for y in (0,1)]
    s = [mu[y]-diagonal[y] for y in (0,1)]
    tv = sum(r,F(0))
    kernel = [[(diagonal[x] if x==y else F(0)) + (r[x]*s[y]/tv if tv else F(0))
               for y in (0,1)] for x in (0,1)]
    assert [sum(row,F(0)) for row in kernel] == list(p)
    assert [sum(kernel[x][y] for x in (0,1)) for y in (0,1)] == list(mu)
    for y in (0,1):
        if mu[y]:
            assert kernel[y][y]/mu[y] == min(F(1),p[y]/mu[y])
    return kernel


def check_case(seed,degree,binary,explicit_coupling=False):
    settings = dict(domain=5,t=2,k=2,q=1) if explicit_coupling else dict(domain=7,t=3,k=2,q=2)
    root,p,leaves = make_case(seed,degree,binary,**settings)
    t,k,domain = settings['t'],settings['k'],settings['domain']
    delta = root.h
    if not delta:
        return dict(zero=True)
    beta = [F(0) for _ in range(t)]
    drift = F(0)
    mass = F(0)
    joint_delta = F(0)
    cost = Decimal(0)
    direct_leaf_probs = {leaf.leaf_id:F(0) for leaf in leaves}

    # Independent enumeration of full oracle assignments, rather than tree recursion.
    for values in product((0,1),repeat=domain):
        probability = prod((p[x] if values[x] else 1-p[x] for x in range(domain)),start=F(1))
        node=root
        while node.query is not None:
            node=node.children[values[node.query]]
        direct_leaf_probs[node.leaf_id] += probability
    assert sum(direct_leaf_probs.values(),F(0)) == 1
    assert sum((direct_leaf_probs[z.leaf_id]*z.h for z in leaves),F(0)) == delta

    def walk(node,base_prob,ideal_prob,ratios,queries):
        nonlocal drift,mass,cost,joint_delta
        if node.query is None:
            assert base_prob == direct_leaf_probs[node.leaf_id]
            g=node.h
            assert ideal_prob == base_prob*g/delta
            assert prod(ratios,start=F(1)) == delta/g
            mass += ideal_prob
            drift += ideal_prob*sum((r-1 for r in ratios),F(0))
            scores = [c.base(node.assignment)**degree for c in node.candidates]
            joint_delta += base_prob*prod(scores,start=F(1))
            step={x:i for i,x in enumerate(queries)}
            loads={x:sum(x in c.support for c in node.candidates) for x in queries}
            csum=sum((phi(F(n,degree)) for n in loads.values()),Decimal(0))
            cost=max(cost,csum)
            for j,c in enumerate(node.candidates):
                agreement=prod((min(F(1),ratios[step[x]]) for x in c.support),start=F(1))
                beta[j] += ideal_prob*scores[j]*agreement
            return
        x=node.query
        assert x not in queries
        prior=(1-p[x],p[x])
        mu=tuple(prior[y]*node.children[y].h/node.h for y in (0,1))
        maximal_kernel(prior,mu)
        for y in (0,1):
            if mu[y]:
                walk(node.children[y],base_prob*prior[y],ideal_prob*mu[y],
                     ratios+(prior[y]/mu[y],),queries+(x,))

    walk(root,F(1),F(1),(),())
    assert mass==1
    assert drift<=0
    assert all(x>0 for x in beta)
    rhs_log=cost+sum((dec(b).ln()/degree for b in beta),Decimal(0))
    assert dec(delta).ln() <= rhs_log+Decimal('1e-45')

    # For binary scores the tilt is unchanged for every common positive weight,
    # so the same extracted beta values validate the optimized weight inequality.
    optimized_margin=None
    if binary:
        K=Decimal(t*k)
        logP=sum((dec(b).ln() for b in beta),Decimal(0))
        bound_log=(logP+K*(1-(logP/K).exp()))/degree
        assert joint_delta==delta
        assert dec(delta).ln() <= bound_log+Decimal('1e-45')
        optimized_margin=float(bound_log-dec(delta).ln())

    if explicit_coupling:
        actual=[F(0) for _ in range(t)]
        joint_mass=F(0)

        def coupled(node,actual_table,probability):
            nonlocal joint_mass
            if node.query is None:
                joint_mass += probability
                for j,c in enumerate(node.candidates):
                    actual[j] += probability*c.base(actual_table)**degree
                return
            x=node.query
            assert x not in actual_table
            prior=(1-p[x],p[x])
            mu=tuple(prior[y]*node.children[y].h/node.h for y in (0,1))
            kernel=maximal_kernel(prior,mu)
            for real in (0,1):
                for ideal in (0,1):
                    if kernel[real][ideal]:
                        coupled(node.children[ideal],actual_table|{x:real},probability*kernel[real][ideal])

        coupled(root,{},F(1))
        assert joint_mass==1
        assert all(actual[j]>=beta[j] for j in range(t))

    return dict(zero=False,drift=str(drift),beta=[str(x) for x in beta],
                delta=str(delta),fractional_log_margin=float(rhs_log-dec(delta).ln()),
                optimized_log_margin=optimized_margin)


def main():
    records=[]
    explicit_records=[]
    with localcontext() as context:
        context.prec=70
        for degree in (1,2,3):
            for binary in (False,True):
                for seed in range(50):
                    records.append(check_case(100000*degree+1000*binary+seed,degree,binary))
        for degree in (1,2):
            for binary in (False,True):
                for seed in range(3):
                    explicit_records.append(check_case(900000+10000*degree+1000*binary+seed,degree,binary,True))

        # Shared-private-coin counterexample, compared even against the relaxed
        # rational constant 3^2 instead of e^2.
        eta=F(1,16)
        shared=eta
        independent=eta**2
        assert shared>9*eta**2
        assert independent==F(1,256)

    checked=[r for r in records if not r['zero']]
    summary={
        'status':'all checks passed',
        'finite_tree_cases':len(records),
        'nonzero_tilts':len(checked),
        'explicit_joint_coupling_cases':len(explicit_records),
        'explicit_joint_coupling_nonzero_tilts':sum(not r['zero'] for r in explicit_records),
        'exact_arithmetic_checks':[
            'full-oracle enumeration equals decision-tree prior',
            'tilted leaf law and likelihood-ratio telescoping',
            'maximal-coupling marginals and conditional diagonal',
            'nonpositive expected likelihood-ratio drift',
            'actual coupled local score dominates agreement score',
            'shared-coin counterexample with rational upper bound e^2 < 9'
        ],
        'decimal_checks':['fractional overlap inequality','optimized binary overlap bound'],
        'decimal_precision':70,
        'minimum_fractional_log_margin':min(r['fractional_log_margin'] for r in checked),
        'minimum_optimized_log_margin':min(r['optimized_log_margin'] for r in checked if r['optimized_log_margin'] is not None),
        'caveat':'Finite sanity checks, not a universal certificate or a Lean proof.'
    }
    target=Path(__file__).with_name('finite_checks.json')
    target.write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))


if __name__=='__main__':
    main()
