"""CAS-independent exact verifier for the (4,1^m) log-concavity certificate.

Only Python's standard library is used. The proof explains why, on each
specified residue chamber, the claimed minor is a polynomial of degree at
most6 in EACH free variable. Exact agreement on the Cartesian grid0..6
therefore proves the polynomial identity, not merely a bounded experiment.
Nonnegative coefficients and a positive constant then prove strict positivity
for ALL nonnegative values of the free variables. The middle chamber uses
the separately proved strict-concavity inequality in the proof note.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json
import hashlib

HERE=Path(__file__).resolve().parent

def T(d,z):
    if z<0:return F(0)
    n=z//d
    return (F((n+1)*(z+2)*(z+1),2)-F(d*(2*z+3)*n*(n+1),4)
            +F(d*d*n*(n+1)*(2*n+1),12))

def early(k,m):
    return ((m+1)*F((k+2)*(k+1),2)-sum(T(1,k-h)for h in(1,2,3))
            +sum(T(2,k-h)for h in(3,4,5))-T(3,k-6))

def reverse_prefix(j,m):
    return T(3,j)-sum(T(2,j-m-h)for h in(1,2,3))

def minor(vals):
    return vals[1]*vals[1]-vals[0]*vals[2]

def model(row,point):
    pars=row['parameters'];region=row['region']
    if region=='C_early_large':
        v,x=point;k=6*(v+1)+pars['k_mod6'];m=k+x
        return minor([early(k+e,m)for e in(-1,0,1)])
    if region=='C_early_small':
        x,=point;k=pars['k'];m=k+x
        return minor([early(k+e,m)for e in(-1,0,1)])
    if region=='b_stable_large':
        v,=point;j=6*(v+1)+pars['j_mod6']
        return minor([T(3,j+e)for e in(-1,0,1)])
    if region=='b_upper_large':
        v,w=point;u=2*v+4+pars['u_parity'];m=2*u-2+3*w+pars['slack_mod3'];j=m+u
        return minor([reverse_prefix(j+e,m)for e in(-1,0,1)])
    if region=='b_upper_small':
        w,=point;u=pars['u'];m=pars['m0']+3*w+pars['m_extra_mod3'];j=m+u
        return minor([reverse_prefix(j+e,m)for e in(-1,0,1)])
    raise ValueError(region)

def evaluation(row,point):
    total=0
    for term in row['terms']:
        part=term['coefficient']
        for base,power in zip(point,term['powers']):part*=base**power
        total+=part
    return F(total,row['scale'])

def label(row):
    return row['region'],tuple(sorted(row['parameters'].items()))

def main():
    path=HERE/'r4_lc_certificates.json'
    data=json.loads(path.read_text());rows=data['records']
    expected=[]
    for r in range(6):expected.append(('C_early_large',(('k_mod6',r),)))
    for k in range(1,6):expected.append(('C_early_small',(('k',k),)))
    for r in range(6):expected.append(('b_stable_large',(('j_mod6',r),)))
    for s in range(2):
        for r in range(3):expected.append(('b_upper_large',tuple(sorted({'u_parity':s,'slack_mod3':r}.items()))))
    for u in(1,2,3):
        for r in range(3):expected.append(('b_upper_small',tuple(sorted({'u':u,'m0':max(1,2*u-2),'m_extra_mod3':r}.items()))))
    assert len(rows)==32 and sorted(map(label,rows))==sorted(expected)
    grid_checks=0
    for row in rows:
        n=len(row['variables']);assert n in(1,2)
        assert row['identity_degree_bound_per_variable']==6
        assert isinstance(row['scale'],int)and row['scale']>0
        const=0
        powers_seen=set()
        for term in row['terms']:
            powers=tuple(term['powers']);coefficient=term['coefficient']
            assert len(powers)==n and powers not in powers_seen
            powers_seen.add(powers)
            assert all(isinstance(p,int)and 0<=p<=6 for p in powers)
            assert isinstance(coefficient,int)and coefficient>=0
            if not any(powers):const+=coefficient
        assert const>0
        for point in product(range(7),repeat=n):
            assert evaluation(row,point)==model(row,point),(label(row),point)
            grid_checks+=1
    stable=[int(minor([T(3,j+e)for e in(-1,0,1)]))for j in range(1,6)]
    assert stable==data['stable_prefix_small_minors']==[3,3,13,27,27]
    assert data['base_m0_coefficients']==[1,2,2,1]
    assert [minor(data['base_m0_coefficients'][i-1:i+2])for i in(1,2)]==[2,2]
    # Check the closed sum formula separately, to catch implementation mistakes.
    for d in(1,2,3):
        for z in range(-3,31):
            assert T(d,z)==sum(comb(z-d*t+2,2)for t in range(z//d+1))
    result={'status':'PASS','certificate_polynomials':len(rows),
        'exact_identity_grid_points':grid_checks,'degree_bound_per_variable':6,
        'positivity':'Every integer-scaled polynomial has nonnegative coefficients and positive constant.',
        'logical_scope':'Universal chamber identities plus positivity; the complete theorem also uses the middle-region argument in r4_logconcavity_proof.md.',
        'certificate_sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
    (HERE/'r4_lc_verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
