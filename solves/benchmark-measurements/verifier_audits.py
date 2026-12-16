"""Sensitivity of population reconstruction to a randomized complete-run audit."""
from fractions import Fraction as Q
from math import ceil,comb,log,log1p
import json
from pathlib import Path
from stopped_population import dot,kernel

HERE=Path(__file__).resolve().parent


def run():
    record=next(r for r in json.loads((HERE/'stopped-population-results.json').read_text())
                if r['n']==20 and r['k']==17)
    c=Q(record['inverse_tv_exact'])
    eps=1/c
    expected_length=Q(0)
    mat=kernel(20,17)
    from stopped_population import terminal_states
    for row,(_,t) in zip(mat,terminal_states(20,17)):
        expected_length+=t*dot(row,[Q(comb(20,s),2**20) for s in range(21)])
    pairs=[]
    for rate in (Q(0),Q(1,100),Q(1,20),Q(1,10),Q(1)):
        sensitivity=1/(rate+(1-rate)/c)
        pairs.append({'audit_rate':str(rate),'sharp_amplification':float(sensitivity),
                      'extra_rounds_at_chance':float(rate*(20-expected_length))})
    restricted=[Q((-1)**(s-10)*comb(6,s-10),32) if 10<=s<=16 else 0 for s in range(21)]
    limited_tv=sum(abs(dot(row,restricted)) for row in mat)/2
    return {'trials_for_75_percent_test_lower_bound':ceil(log(0.5)/log1p(-float(eps))),
            'bounded_support_10_to_16_tv':str(limited_tv),'audits':pairs}


if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps(run(),indent=2))
