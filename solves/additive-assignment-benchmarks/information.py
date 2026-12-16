"""Evaluate the four-label information cost of at least 80 percent accuracy."""
from fractions import Fraction
from math import log2
from itertools import permutations
from collections import Counter
import json
from incidence import fast_lis

def run():
    ps=list(permutations(range(4)))
    table=[[fast_lis([z.index(i) for i in p]) for p in ps] for z in ps]
    hist={1:1,2:13,3:9,4:1}
    assert all(Counter(row)==hist for row in table+list(zip(*table)))
    def sign(y):return sum((5*t-16)*h*y**t for t,h in hist.items())
    a,b=Fraction(1),Fraction(32)
    for _ in range(80):
        mid=(a+b)/2
        if sign(mid)<0:a=mid
        else:b=mid
    assert sign(a)<=0<=sign(b)
    y=(a+b)/2
    bits=16/5*log2(y)-log2(sum(h*y**t for t,h in hist.items())/24)
    return dict(hist=hist,lo=str(a),hi=str(b),bits80=round(bits,10),
                perfect=round(log2(24),10),one_bit_loss=round(2-2/log2(24),10))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps(run()))
