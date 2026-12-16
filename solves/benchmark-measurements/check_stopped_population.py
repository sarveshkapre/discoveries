"""Independent check using binary words and a closed-form binomial inverse."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product
from math import comb
from pathlib import Path
import json
from stopped_population import dot,kernel,terminal_states


def inverse_column(n,k,won,t):
    need=k if won else n-k+1
    j=n-t
    out=[Q(0)]*(n+1)
    for i in range(j,n-need+1):
        count=need+i
        s=count if won else n-count
        out[s]=Q((-1)**(i-j)*comb(n,count)*comb(i,j),comb(t-1,need-1))
    return out


def check_enumerated():
    for n in range(2,9):
        for k in range(1,n+1):
            counts=Counter()
            for bits in product((0,1),repeat=n):
                successes=0
                for t,b in enumerate(bits,1):
                    successes+=b
                    if successes>=k or t-successes>=n-k+1:
                        counts[(successes>=k,t),sum(bits)]+=1
                        break
            mat=kernel(n,k)
            for j,state in enumerate(terminal_states(n,k)):
                assert [Q(counts[state,s],comb(n,s)) for s in range(n+1)]==mat[j]


def run():
    check_enumerated()
    data=json.loads(Path(__file__).with_name('stopped-population-results.json').read_text())
    for row in data:
        n,k=row['n'],row['k']
        cols=[inverse_column(n,k,*state) for state in terminal_states(n,k)]
        mat=kernel(n,k)
        for j,c in enumerate(cols):
            assert all(dot(v,c)==(i==j) for i,v in enumerate(mat))
        largest=max(sum(abs(x-y) for x,y in zip(a,b))/2 for a,b in combinations(cols,2))
        assert str(largest)==row['inverse_tv_exact']
    return True


if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps({'small_word_enumeration_and_binomial_inversion':run()}))
