#!/usr/bin/env python3
"""Independent exact certificate checker using no logarithm approximation.

Every logarithmic inequality is multiplied by a positive common denominator
and exponentiated. Its exponential is bounded above using rational inputs,
integer powers, and upward rounded dyadic mantissas. The proof of this
arithmetic is documented in INDEPENDENT_VERIFIER.md.

The input polynomial coefficient tables are checked for structure, symmetry,
normalization and collision faces here, but their full combinatorial meaning
is a separate dependency, recounted by the supplied C++ program. The witnesses are dyadic, with rounded
mantissas. The additional rational factor 10^9 / (10^9-1) proves the stated
strict logarithmic margin, without taking logarithms.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm,prod
import gzip,hashlib,itertools,json
from functools import lru_cache

from collections import Counter
from hashlib import sha256
from itertools import permutations
from math import prod, factorial
from pathlib import Path
import subprocess

ROOT=Path(__file__).resolve().parent
EXPECTED={12:"0b521d66919407b69fcf4acdd1a1d686675f538b04158ed814e61c4486d34764",14:"037783b9cfe3b817c59541453a263048040a67b3641879bc02f71f8f8456821b"}

def rebuild(degree):
    counts=(4,degree-11)+(1,)*7
    rows=sorted(set(permutations(counts)))
    N=len(rows)*factorial(degree)//prod(map(factorial,counts))
    weights=Counter(tuple(sorted(zip(counts,y,z))) for y in rows for z in rows)
    powers=[(a,b,c,degree-a-b-c) for a in range(degree+1)
            for b in range(degree-a+1) for c in range(degree-a-b+1)]
    cases=sorted(weights)
    lines=[" ".join(map(str,[i]+[v for row in case for v in row]))
           for i,case in enumerate(cases)]
    raw=subprocess.run([str(ROOT/"recount")],input="\n".join(lines)+"\n",
                       capture_output=True,text=True,check=True)
    result=raw.stdout.splitlines()
    if len(result)!=len(cases):
        raise ValueError("missing symmetry classes")
    totals=[0]*len(powers)
    digest=sha256()
    for i,(line,case) in enumerate(zip(result,cases)):
        idx,*coeff=map(int,line.split())
        if idx!=i or len(coeff)!=len(powers) or min(coeff)<0:
            raise ValueError("unexpected coefficient output")
        row=lines[i]+" "+str(weights[case])+" "+" ".join(map(str,coeff))+"\n"
        digest.update(row.encode("ascii"))
        for j,x in enumerate(coeff):
            totals[j]+=weights[case]*x
    if digest.hexdigest()!=EXPECTED[degree]:
        raise ValueError("reference coefficient digest mismatch")
    print(f"degree {degree}, {len(rows)} profiles, {len(cases)} classes, "
          f"{len(powers)*len(cases)} coefficients, sha256 {digest.hexdigest()}")
    # With the second and third words equal, the remaining exponents
    # count the agreements of the first word with the second one.
    table=dict(zip(powers,totals))
    hist=[table[j,0,0,degree-j] for j in range(degree+1)]
    if sum(hist)!=N or hist[-1]!=1:
        raise ValueError("wrong pair counts")
    return N,hist,[(p,v) for p,v in table.items() if v]

PRECISION=256

def require(p,msg):
    if not p:raise RuntimeError(msg)

def ceiling(a,b):return -((-a)//b)

def normalize(m,e):
    """Round m*2**e up to at most PRECISION mantissa bits."""
    while m.bit_length()>PRECISION:
        shift=m.bit_length()-PRECISION
        m=ceiling(m,1<<shift);e+=shift
    return m,e

def rational_upper(x):
    require(x>0,'nonpositive rational factor')
    n,d=x.numerator,x.denominator
    shift=PRECISION+d.bit_length()-n.bit_length()
    if shift>=0:m=ceiling(n<<shift,d)
    else:m=ceiling(n,d<<(-shift))
    return normalize(m,-shift)

def multiply(a,b):return normalize(a[0]*b[0],a[1]+b[1])

def power(x,k):
    require(isinstance(k,int) and k>=0,'invalid exponent')
    y=(1,0)
    while k:
        if k&1:y=multiply(y,x)
        k>>=1
        if k:x=multiply(x,x)
    return y

def product_bound(factors,denominator):
    out=(1,0)
    for x,r in factors:
        k=r*denominator
        require(k.denominator==1,'exponents not cleared')
        k=k.numerator
        if k<0:x=1/x;k=-k
        if k:out=multiply(out,power(rational_upper(x),k))
    return out

def strict_below_one(bound):
    m,e=bound
    return m.bit_length()+e<=0

def evaluate_polynomial(terms,denominator,point):
    scale=lcm(*(v.denominator for v in point))
    integers=[v.numerator*(scale//v.denominator) for v in point]
    table=[[v**j for j in range(15)] for v in integers]
    numerator=sum(coefficient*prod(table[s][exponent] for s,exponent in enumerate(exponents)) for exponents,coefficient in terms)
    return F(numerator,denominator*scale**14)

@lru_cache(None)
def coefficients():
    return rebuild(14)

def data_for(kind):
    N,hist,terms4=coefficients()
    require(sum(hist)==N==43589145600,'pair histogram normalization')
    if kind=='pair':
        terms=[((j,14-j),n) for j,n in enumerate(hist) if n]
        return terms,N,[F(1,9),F(8,9)],[[0,1]],[(F(1),F(0)),(F(0),F(1))],4
    terms=terms4
    require(all(sum(k)==14 and v>=0 for k,v in terms),'invalid terms')
    lookup=dict(terms);require(len(lookup)==len(terms),'duplicate exponent')
    for k,v in terms:
        for perm in itertools.permutations(k[1:]):require(lookup.get(k[:1]+perm,0)==v,'state symmetry')
    require([lookup.get((j,14-j,0,0),0) for j in range(15)]==hist,'collision face')
    vertices=[(F(1),F(0),F(0),F(0)),(F(0),F(1),F(0),F(0)),
              (F(0),F(1,2),F(1,2),F(0)),(F(0),F(1,3),F(1,3),F(1,3))]
    return terms,N*N,[F(1,81),F(8,81),F(8,81),F(8,81)],[[0,1,1,0],[0,1,0,1],[0,0,1,1]],vertices,8

def excluded(vertices,kind,alpha,delta,e):
    u=delta*e
    if kind=='pair':return min(v[1] for v in vertices)>min(3*u,2*u+alpha/3)
    if min(v[0] for v in vertices)>(3-alpha-9*u)/2:return True
    for i,j in itertools.combinations(range(1,4),2):
        if max(v[i]+v[j] for v in vertices)<max(2*u,(alpha+6*u-1)/2):return True
    for i in range(1,4):
        if min(2*v[0]-3*v[i] for v in vertices)>3-alpha-12*u:return True
    return False

def read_witnesses(kind):
    size=2 if kind=='pair' else 4
    n=5 if size==2 else 11
    name=kind+'.txt'
    expected=json.loads((ROOT/'hashes.json').read_text())[name]
    with gzip.open(ROOT/(name+'.gz'),'rb') as file:
        raw=file.read(8000000)
    require(len(raw)<8000000 and hashlib.sha256(raw).hexdigest()==expected,
            'witness checksum mismatch')
    leaves=[]
    for line in raw.decode('ascii').splitlines():
        path,*data=line.split()
        if not data:
            leaves.append(dict(kind='X',path=path))
            continue
        require(len(data)==2*n,'bad dyadic record')
        xs=[]
        for m,e in zip(data[::2],data[1::2]):
            m,e=int(m),int(e)
            require(0<m<2**42 and abs(e)<=512,'unexpected scale')
            xs.append(m*F(2)**e)
        leaves.append(dict(kind='N',path=path,z=xs[:size],x=xs[size:2*size],t=xs[2*size:]))
    return leaves,expected

def verify(kind):
    require(kind in ('pair','triple'),'invalid certificate kind')
    leaves,digest=read_witnesses(kind)
    alpha,delta,g=F(106,135),F(5671,15120),F(1162583,1000000)
    e=(3-alpha)/6;terms,den,c,rows,initial,k=data_for(kind)
    # Exact common period and first moment check.
    D=lcm(14,((1-alpha)/2).denominator,(alpha/3).denominator)
    n2=int(D*(1-alpha)/2);n3=int(D*alpha/3);m=n2+n3;r=D//14;n=4*m
    require(2*n2+3*n3==D,'incorrect period')
    require(43589145600**r*g.denominator**n>9**(D-m)*g.numerator**n,'first moment failed')
    # Build trie; every edge label is (i,j,which endpoint replaced).
    trie={}
    for leaf in leaves:
        p=leaf['path'];require(isinstance(p,str) and len(p)%3==0,'invalid path')
        cur=trie
        for j in range(0,len(p),3):
            require('leaf' not in cur,'leaf prefix conflict')
            step=p[j:j+3];require(all(x.isdigit() for x in step),'invalid edge')
            cur=cur.setdefault(step,{})
        require(not cur,'duplicate path or internal node');cur['leaf']=leaf
    stack=[(trie,initial,'')];counts={'leaves':0,'excluded':0,'vertices':0};max_bits=None
    while stack:
        cur,vertices,pathstr=stack.pop()
        if 'leaf' not in cur:
            keys=sorted(cur);require(len(keys)==2,'incomplete binary subdivision')
            require(keys[0][:2]==keys[1][:2] and keys[0][2]=='0' and keys[1][2]=='1','different bisections')
            i,j=map(int,keys[0][:2]);require(0<=i<j<len(vertices),'bad edge endpoints')
            midpoint=tuple((a+b)/2 for a,b in zip(vertices[i],vertices[j]))
            for step in keys:
                child=vertices.copy();child[[i,j][int(step[2])]]=midpoint
                stack.append((cur[step],child,pathstr+step))
            continue
        leaf=cur['leaf'];counts['leaves']+=1
        if leaf['kind']=='X':
            require(excluded(vertices,kind,alpha,delta,e),'unsafe domain exclusion: '+pathstr);counts['excluded']+=1;continue
        require(leaf['kind']=='N','unknown leaf')
        z,x,t=([F(a) for a in leaf[key]] for key in ('z','x','t'))
        require(len(z)==len(x)==len(c) and len(t)==len(rows),'wrong witness dimensions')
        require(all(a>0 for a in z+x+t),'witness nonpositive')
        require(all(a>=1 for a in t) if kind=='triple' else all(a<=1 for a in t),'wrong tilt direction')
        Fval=evaluate_polynomial(terms,den,z);require(Fval>0,'zero polynomial')
        tau=[prod(t[j]**rows[j][s] for j in range(len(rows))) for s in range(len(c))]
        common=[(F(10**9,10**9-1),F(1)),(Fval,F(1,14)),(g,k*e)]+[(v,-delta*e) for v in t]
        for d,weight in ((2,(1-alpha)/2),(3,alpha/3)):
            rd=sum(c[s]**(1-d)*tau[s]*x[s]**d for s in range(len(c)))
            common.append((rd,weight))
        denominator=lcm(*(w.denominator for _,w in common),*(h.denominator for v in vertices for h in v))
        common_bound=product_bound(common,denominator)
        for vertex in vertices:
            variable=[(h/(zs*xs),h) for h,zs,xs in zip(vertex,z,x) if h]
            bound=multiply(common_bound,product_bound(variable,denominator))
            require(strict_below_one(bound),'product inequality failed at '+pathstr+' '+str(vertex))
            counts['vertices']+=1
    require(counts['leaves']==len(leaves),'unvisited leaves')
    result={'passed':True,'method':'integer rational products; upward dyadic rounding; no logarithms',
            'precision_bits':PRECISION,'kind':kind,'g':str(g),'alpha':str(alpha),'delta':str(delta),
            **counts,'period':{'ports':D,'constraints':r,'degree2':n2,'degree3':n3,'ternary_length':n},
            'input_sha256':digest,'margin':'1/1000000000'}
    return result

if __name__=='__main__':
    rebuild(12)
    for kind in ['pair','triple']:
        print(json.dumps(verify(kind),indent=2),flush=True)
