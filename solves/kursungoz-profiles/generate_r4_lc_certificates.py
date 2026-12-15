"""Generate exact polynomial positivity certificates for all (4,1^m).

This generator uses SymPy. The independent verifier uses only fractions and
integer arithmetic from Python's standard library.
"""
from pathlib import Path
import json
import sympy as S

v,w,x=S.symbols('v w x', integer=True, nonnegative=True)
records=[]

def T(d,z,n):
    """Sum_{t=0}^n binom(z-d*t+2,2), expanded as a polynomial."""
    z,n=S.sympify(z),S.sympify(n)
    return S.expand((n+1)*(z+2)*(z+1)/2
        -S.Rational(d,4)*(2*z+3)*n*(n+1)
        +S.Rational(d*d,12)*n*(n+1)*(2*n+1))

def record(region, variables, params, values):
    f=S.Poly(S.expand(values[1]**2-values[0]*values[2]), *variables)
    assert all(c>=0 for _,c in f.terms())
    assert f.TC()>0
    scale=int(S.ilcm(*[S.denom(c)for c in f.coeffs()]))
    terms=[{'powers':list(mon),'coefficient':int(c*scale)}for mon,c in f.terms()]
    records.append({'region':region,'variables':[str(y)for y in variables],
                    'parameters':params,'scale':scale,'terms':terms,
                    'polynomial':str(f.as_expr()),
                    'identity_degree_bound_per_variable':6})

# C centers 1<=k<=m. For k>=6, residue modulo6 fixes all floor terms.
for r in range(6):
    k=6*(v+1)+r;m=k+x
    vals=[]
    for e in(-1,0,1):
        z=k+e
        td=lambda d,h:T(d,z-h,(6//d)*(v+1)+(r+e-h)//d)
        vals.append((m+1)*(z+2)*(z+1)/2
            -sum(td(1,h)for h in(1,2,3))
            +sum(td(2,h)for h in(3,4,5))-td(3,6))
    record('C_early_large',(v,x),{'k_mod6':r},vals)

def tsmall(d,z):
    if z<0:return S.Integer(0)
    return sum(S.binomial(z-d*t+2,2)for t in range(z//d+1))

for k in range(1,6):
    m=k+x;vals=[]
    for e in(-1,0,1):
        z=k+e
        vals.append((m+1)*S.binomial(z+2,2)
            -sum(tsmall(1,z-h)for h in(1,2,3))
            +sum(tsmall(2,z-h)for h in(3,4,5))-tsmall(3,z-6))
    record('C_early_small',(x,),{'k':k},vals)

# Stable reverse prefix b_j=T3(j). Atj=m, actual minor is larger.
for r in range(6):
    vals=[T(3,6*(v+1)+r+e,2*(v+1)+(r+e)//3)for e in(-1,0,1)]
    record('b_stable_large',(v,),{'j_mod6':r},vals)

# Remaining reversed half j=m+u, u>=4, m>=2u-2.
for s in range(2):
    for r in range(3):
        u=2*v+4+s;slack=3*w+r;m=2*u-2+slack;j=m+u;vals=[]
        for e in(-1,0,1):
            value=T(3,j+e,2*v+w+(10+3*s+r+e)//3)
            value-=sum(T(2,u+e-h,v+(4+s+e-h)//2)for h in(1,2,3))
            vals.append(value)
        record('b_upper_large',(v,w),{'u_parity':s,'slack_mod3':r},vals)

# The remaining u=1,2,3, with m>=max(1,2u-2).
for u in(1,2,3):
    for r in range(3):
        m0=max(1,2*u-2);m=m0+3*w+r;j=m+u;vals=[]
        for e in(-1,0,1):
            value=T(3,j+e,w+(m0+r+u+e)//3)
            value-=sum(tsmall(2,u+e-h)for h in(1,2,3))
            vals.append(value)
        record('b_upper_small',(w,),{'u':u,'m0':m0,'m_extra_mod3':r},vals)

small=[int(tsmall(3,j)**2-tsmall(3,j-1)*tsmall(3,j+1))for j in range(1,6)]
assert all(z>0 for z in small)
result={'claim':'Strict coefficient log-concavity of sum_(t=0)^m [t+1]_q[t+2]_q[t+3]_q for every m>=0',
 'status':'Exact algebraic certificates, combined with the proved middle-region strict concavity; not Lean-verified; novelty unconfirmed',
 'certificate_count':len(records),'records':records,
 'stable_prefix_small_minors':small,
 'base_m0_coefficients':[1,2,2,1],
 'proof_file':'r4_logconcavity_proof.md',
 'independent_verifier':'verify_r4_lc_certificates.py'}
Path(__file__).with_name('r4_lc_certificates.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'certificate_count':len(records),'all_coefficients_nonnegative':True,
                  'all_constants_strictly_positive':True,'small_stable_minors':small}))
