if not __debug__: raise RuntimeError('Use Python without -O')
from itertools import combinations, product

# All recurrence words of length 16, retaining the symbols actually tested.
for k in [1,3]:
    for J in combinations(range(4),k):
        count=0
        for p in product((0,1),repeat=16):
            if any(not (p[i] or p[i+1]) for i in range(15)):
                continue
            if any(sum(p[i+j] for j in J)%2 for i in range(12)):
                continue
            w=p[min(J):12+max(J)]
            assert max(J)-min(J)==2
            assert all(sum(w[i:i+3])==2 for i in range(len(w)-2))
            count+=1
        print('Odd support',J,'admissible words',count)
        assert (count>0)==(k==3 and max(J)-min(J)==2)
# All sum-one vectors modulo 4 with last coefficient 2 mod 4.
x=[i for i in range(15) if i%4!=1]
for coeff in product(range(4),repeat=4):
    if (sum(coeff)+2)%4!=1:
        continue
    marks=[sum(a*y for a,y in zip(coeff+(2,),x[i:i+5]))%4 for i in range(3)]
    assert any(m!=1 for m in marks)
print('All 64 vectors modulo 4 ruled out on the periodic pattern.')

# Check complete cycles of the reversible width-s recurrence independently.
from math import gcd
tested = 0
for s in range(2,13):
    for r in range(1,s):
        if gcd(r,s)>2:continue
        visited=set()
        for init in range(1<<s):
            if init in visited:continue
            v=init
            bits=[]
            while v not in visited:
                visited.add(v)
                bits.append(v&1)
                v=(v>>1)|(((v^(v>>r))&1)<<(s-1))
            assert v==init
            if any(bits[i-1]==bits[i]==0 for i in range(len(bits))):continue
            tested+=1
            assert len(bits)==3 and sum(bits)==2
print('Three-odd cycles through span 12 checked.',tested,'admissible cycles.')
