"""Discover Gram changes by least squares in coordinates whitened by the old certificate.

Only the resulting explicit decimal free coordinates are inputs to coupled.py.
The exploratory linear algebra here makes no certification decisions.
"""
import argparse
from decimal import Decimal
from math import sqrt
from pathlib import Path
import json
import numpy as np
from coupled import Model,arb,arb_mat,v


def whitening(block):
    n=len(block)
    ell=[[arb(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            val=block[i][j]
            for k in range(j): val -= ell[i][k]*ell[j][k]
            ell[i][j]=val.sqrt() if i==j else val/ell[j][j]
    inv=arb_mat(ell).inv()
    return np.array([[float(inv[i,j]) for j in range(n)] for i in range(n)])


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--strong',action='store_true')
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--directions',type=int,default=3)
    parser.add_argument('--steps',type=int,default=6)
    parser.add_argument('--archive',type=Path,required=True)
    args=parser.parse_args()
    if args.out.exists():
        parser.error('Choose an unused output file.')
    model=Model(args.archive,args.strong,768)
    nvar=len(model.pos)
    coords=[]
    for b,indices in enumerate(model.indices):
        choices=[(0,0),(0,1),(1,1),(0,2),(0,3),(0,5),(0,9),(0,len(indices)//2),(0,len(indices)-1),(1,2),(2,2)]
        coords.extend((b,i,j) for i,j in choices[:args.directions] if (b,i,j) not in model.pivot_set)
    terms=model.terms(coords)
    right=[model.residual,{'obj':-1}]
    for loc in coords:
        kind,poly=terms[loc]
        right.append({r:-a for r,a in v.coeffs_for(kind,poly,model.strong).items()})
    print('solving',len(right),'columns',flush=True)
    result=model.solve(right)
    model.apply({loc:result[k,0] for k,loc in enumerate(model.pos)})
    wh=[]
    for b,block in enumerate(model.blocks):
        n=len(block)
        dirs=np.zeros((len(right)-1,n,n))
        for k,(bb,i,j) in enumerate(model.pos):
            if bb==b:
                for t in range(len(right)-1):
                    dirs[t,i,j]=dirs[t,j,i]=float(result[k,t+1])
        for k,(bb,i,j) in enumerate(coords):
            if bb==b:
                dirs[k+1,i,j]=dirs[k+1,j,i]=1.
        if np.any(dirs):
            R=whitening(block)
            whitened=(R@dirs)@R.T
            wh.append((b,(whitened+whitened.transpose(0,2,1))*.5))
    n=len(coords)+1
    cumulative=np.zeros(n)
    for iteration in range(args.steps):
        design=np.concatenate([m.reshape(n,-1) for _,m in wh],axis=1)
        norms=np.linalg.norm(design,axis=1)
        assert min(norms)>0
        design /= norms[:,None]
        x,_,rank,_=np.linalg.lstsq(design[1:].T,-design[0],rcond=1e-13)
        del design
        weights=np.r_[1,x*norms[0]/norms[1:]]
        rays=[np.tensordot(weights,m,axes=1) for _,m in wh]
        smallest,limit=min((np.linalg.eigvalsh(ray)[0],b+1) for (b,_),ray in zip(wh,rays))
        step=-1/smallest*(0.98 if iteration+1==args.steps else 0.70)
        cumulative+=weights*step
        print('step',iteration+1,'decrement',step,'cumulative',cumulative[0],'limiting block',limit,'rank',rank,flush=True)
        if iteration+1<args.steps:
            for k,((b,mat),ray) in enumerate(zip(wh,rays)):
                nblock=ray.shape[0]
                delta=np.eye(nblock)+step*ray
                R=np.linalg.inv(np.linalg.cholesky(delta))
                updated=(R@mat)@R.T
                wh[k]=(b,(updated+updated.transpose(0,2,1))*.5)
    record={'strengthened':args.strong,'objective':str(model.reference-Decimal(str(float(cumulative[0])))),
            'free_gram_changes':[[*loc,str(float(w))] for loc,w in zip(coords,cumulative[1:]) if w!=0.]}
    args.out.write_text(json.dumps(record,indent=2)+'\n')


if __name__=='__main__': main()
