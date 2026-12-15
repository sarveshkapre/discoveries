"""Construct univariate projection certificates for rational shared-arm ratios."""
from collections import defaultdict
from functools import lru_cache
from math import comb
from pathlib import Path
import subprocess
import sys

@lru_cache(None)
def midpoint_power(i, j):
    return [sum((-1)**k * comb(i,k) * comb(j,l-k)
                for k in range(max(0,l-j),min(i,l)+1)) for l in range(i+j+1)]

def centered(rows):
    # x denotes the input midpoint, y the square of its input half-width.
    out = defaultdict(int)
    for i,j,k,c in rows:
        for l,n in enumerate(midpoint_power(i,j)):
            out[i+j-l,l,k] += n*c
    assert all(l%2==0 or c==0 for (_,l,_),c in out.items())
    return {(i,l//2,k): c for (i,l,k),c in out.items() if c}

def section(poly,axis,level):
    cols=defaultdict(lambda:defaultdict(int))
    for (i,j,k),c in poly.items():
        e,other=(i,j) if axis=='center' else (j,i)
        cols[other][k]+=c*level**e
    return '+'.join('('+ '+'.join(f'({c})*r^{k}' for k,c in col.items() if c) +f')*x^{i}' for i,col in cols.items() if any(col.values()))

def gp_run(script):
    p=subprocess.run(['gp','-q','-f'],input=script+'\nquit\n',capture_output=True,text=True)
    err=[l for l in p.stderr.splitlines() if '***' in l and 'Warning:' not in l]
    if err or p.returncode:raise RuntimeError(p.stderr)
    return p.stdout

def main(path):
    rows=[list(map(int,l.split())) for l in Path(path).read_text().splitlines()]
    degree=max(sum(t[:3]) for t in rows)
    a=centered(rows)
    b={(i,j,degree-i-2*j-k):n for (i,j,k),n in a.items()}
    print('homogeneous degree, input degree, centered bidegrees',degree,max(i+2*j for i,j,k in a),max(i for i,j,k in a),max(j for i,j,k in a),flush=True)
    e=max(j for i,j,k in a)
    def leading(poly):
        assert all(i==0 for (i,j,k),c in poly.items() if j==e)
        return '+'.join(f'({c})*r^{k}' for (i,j,k),c in poly.items() if j==e)
    print(gp_run(f'A={leading(a)}; B={leading(b)}; print("top width gcd degree ",poldegree(gcd(A,B),r)); if(poldegree(gcd(A,B),r)>0,error("common leading zero"));'),flush=True)
    for axis,levels in [('center',[7,11])]:
        pieces=['default(parisizemax,900000000);']
        degree_axis=max(key[1 if axis=='center' else 0] for key in a)
        for t,level in enumerate(levels):
            pieces+=['A='+section(a,axis,level)+';', 'B='+section(b,axis,level)+';',
                     f'if(poldegree(A,x)!={degree_axis} || poldegree(B,x)!={degree_axis},error("section lost degree"));',
                     f'J{t}=polresultant(A,B,x);',f'if(!J{t},error("zero projection"));',
                     f'print("{axis} {level} degree ",poldegree(J{t},r));']
        pieces+=['G=gcd(J0,J1);','print("gcd degree ",poldegree(G,r));','print("rational exceptions ",nfroots(,G));',
                 'S=G/gcd(G,deriv(G,r));print("squarefree gcd ",factor(S)[,1]~);']
        print(gp_run('\n'.join(pieces)),flush=True)
if __name__=='__main__':
    main(sys.argv[1])
