"""Small or adversarial checks, using only files beside this script and in the scratch directory."""
import json
import runpy
import sys
from pathlib import Path
from math import gcd
from contextlib import redirect_stdout
from io import StringIO

here=Path(__file__).resolve().parent


def reject(fn,data):
    try:
        with redirect_stdout(StringIO()):
            fn(data)
    except (AssertionError,ArithmeticError,ValueError):
        return
    raise ArithmeticError('accepted corrupt certificate')


def trials():
    h=runpy.run_path(str(here/'heights.py'))
    cases=0
    for A,D in [(4081,4013),(7137,4013),(8001,4013),(6001,4001),(23459,16918)]:
        for Q in (1,2,9,73,256):
            for K in (1,3,11):
                brute={(p,q) for q in range(1,Q+1) for p in range(q+1,2*q)
                       if gcd(p,q)==1 and abs(A*q-D*p)*q<K*D}
                got=list(h['slopes'](A,D,Q,K))
                assert len(got)==len(brute) and set(got)==brute
                cases+=1
    for k in [5,6]:
        for f in h['ratios'](k):
            a,b=f.denominator,f.numerator
            Q=257
            c=3 if k==5 else 7
            step=k-4
            data={x:h['values']((x-c)//step,k) for x in range(c,2*Q+1,step)}
            want=[]
            for x in range(c,Q+1,step):
                for y in range(x+step,2*x,step):
                    if a*data[y][0]==b*data[x][0]:
                        want.append(((x-c)//step,(y-c)//step,
                                     data[y][1]==data[x][1],y>=x+step*k))
            got=h['roots'](k,a,b,Q)[1]
            assert want==got
    print(cases,'slope comparisons and 11 height comparisons passed.')


def mutations(folder):
    u=runpy.run_path(str(here/'verify_runge.py'))['verify']
    doc=(here/'runge_certificate.json').read_text()
    for key in ['polynomial_signs','results']:
        data=json.loads(doc)
        data[key].pop()
        reject(u,data)
    data=json.loads(doc)
    data['polynomial_signs'][0]['positive_shifted_coefficients'][0]+=1
    reject(u,data)
    data=json.loads(doc)
    data['results'][1]['product_hits']=[]
    reject(u,data)
    v=runpy.run_path(str(here/'verify_transport.py'))['check_certificate']
    data=json.loads((folder/'transport_certificate.json').read_text())
    reject(v,data[:-1])
    reject(v,[data[1]]+data[1:])
    first=next(z for z in data if (z['k'],z['a'],z['b'])==(5,1,2))
    for key,value in [('bound','0'),('root_lower','-1'),('r',2)]:
        save=first[key]
        first[key]=value
        reject(v,data)
        first[key]=save
    first['terms'][0][3]+=1
    reject(v,data)
    print('Ten certificate mutations rejected.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions.')
    if len(sys.argv)!=2:raise SystemExit('Pass the scratch directory as the only argument.')
    trials()
    mutations(Path(sys.argv[1]))
