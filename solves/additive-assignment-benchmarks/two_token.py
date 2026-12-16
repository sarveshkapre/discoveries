"""Exhaust equal-length two-token completions under locally additive raw scores."""
from itertools import permutations
from math import exp, log, log1p, cosh, isclose, fsum
import json

def logsum(scores):
    m = max(scores)
    return m + log(fsum(exp(x - m) for x in scores))

def enumerate_cases(n, alpha):
    # Every context can be relabeled to identity. Exhaust all contexts through n=6,
    # then sample diverse permutations for larger cases to check equivariance.
    from random import Random
    rng = Random(1337+n)
    maps = list(permutations(range(n))) if n <= 6 else [rng.sample(range(n), n) for _ in range(80)]
    absolute = []
    shares = []
    valid_mass = []
    first_hits = joint_hits = same_suffix_hits = raw_residual_checks = 0
    lowest_share = 1
    for p in maps:
        r = [p.index(j) for j in range(n)]
        for q in range(n):
            x = [alpha*(q-t) for t in r]
            norm = logsum(x)
            first = [v-norm for v in x]
            end = [-log1p(exp(2*v)) for v in x]
            other = [-log1p(exp(-2*v)) for v in x]
            scores = [a+b for a,b in zip(first,end)]
            assert all(isclose(a, -norm-log(2*cosh(v)), abs_tol=2e-12) for a,v in zip(scores,x))
            assert isclose(fsum(exp(f+e)+exp(f+o) for f,e,o in zip(first,end,other)),1,abs_tol=1e-13)
            # Recover each local raw score from two one-factor slices minus the grand anchor.
            for coeff in [1,-2,0]:
                for j in range(n):
                    expected = coeff*alpha*(q-j) + coeff*alpha*(-r[j]) - coeff*alpha*(-j)
                    assert isclose(expected, coeff*x[j], abs_tol=1e-12)
                    raw_residual_checks += 1
            target=p[q]
            assert scores[target]>max(v for j,v in enumerate(scores) if j!=target)
            w=max(range(n),key=first.__getitem__)
            first_hits+=int(w==target)
            joint_hits+=int(max(range(n),key=scores.__getitem__)==target)
            same_suffix_hits+=int(max(range(n),key=lambda j:first[j]-log(2))==target)
            probability=exp(scores[target])
            share=exp(scores[target]-logsum(scores))
            absolute.append(probability)
            shares.append(share)
            valid_mass.append(exp(logsum(scores)))
            lowest_share=min(lowest_share,share)
    count=len(absolute)
    assert first_hits==same_suffix_hits==len(maps) and joint_hits==count
    mean_abs=fsum(absolute)/count
    assert isclose(mean_abs,1/(2*n),abs_tol=1e-14)
    return dict(labels=n,scale=alpha,contexts=len(maps),count=count,local_scores_checked=raw_residual_checks,
                first_hits=first_hits,exact_name_winner_hits=joint_hits,shared_probability_control_hits=same_suffix_hits,
                mean_correct_absolute=mean_abs,mean_share=fsum(shares)/count,minimum_share=lowest_share,
                mean_valid_mass=fsum(valid_mass)/count)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    out=[enumerate_cases(n,a) for n in range(2,9) for a in [0.5,2,8]]
    print(json.dumps(out,indent=1))
