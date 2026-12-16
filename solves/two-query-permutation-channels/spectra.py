"""Independent dense Gram calculation for the manuscript's finite selector examples."""
import ast
from itertools import permutations
from pathlib import Path

import numpy as np

here=Path(__file__).resolve().parent
def eigenvalues(n,a,b):
    perms=np.array(list(permutations(range(n))),dtype=np.int32)
    indices=np.arange(len(perms))
    # Indicator matrix for each observed transcript, normalized to unit L2 norm.
    # X X^t is a sum of conditional expectation projections. On the centered
    # subspace its nonzero eigenvalues equal those of X^t (I - 11^t/m) X.
    cols=[]
    for d in range(n):
        y=perms[:,d]
        second=(a[y]*d+b[y])%n
        _,group,counts=np.unique(n*y+perms[indices,second],return_inverse=True,return_counts=True)
        cols.append((group.ravel(),counts))
    blocks=[]
    for g,counts in cols:
        line=[]
        for h,other in cols:
            joint=np.bincount(g*len(other)+h,minlength=len(counts)*len(other)).reshape((len(counts),len(other)))
            normal=np.sqrt(np.outer(counts.astype(float),other.astype(float)))
            line.append(joint/normal-normal/len(perms))
        blocks.append(line)
    gram=np.block(blocks)
    assert np.allclose(gram,gram.T,atol=1e-14)
    spectrum=np.linalg.eigvalsh(gram)
    if n==5:
        # Independent permutation-space construction of each conditional matrix.
        direct=np.zeros((len(perms),len(perms)))
        for idx,counts in cols:
            direct+=(idx[:,None]==idx[None,:])/counts[idx][:,None]
        direct-=n/len(perms)
        ev=np.linalg.eigvalsh(direct)
        assert np.allclose(ev[-2:],spectrum[-2:],rtol=0,atol=1e-11)
    return spectrum
ref={}
for line in (here/'spectral_probe_results.txt').read_text().splitlines():
    n,name,values=line.split(maxsplit=2);ref[int(n),name]=np.array(ast.literal_eval(values))
out=[];corrections=[];original=[]
for n in range(5,9):
    cases=[('translation',np.ones(n,dtype=int),np.arange(n)),('constant_shift',np.ones(n,dtype=int),np.ones(n,dtype=int))]
    if n in [5,7]:
        rng=np.random.default_rng(7241+n)
        cases.extend((f'random{j}',rng.integers(1,n,n),rng.integers(0,n,n)) for j in range(3))
    for name,a,b in cases:
        spectrum=eigenvalues(n,a,b)
        value=spectrum[-2:]; saved=ref[n,name]

        assert abs(saved[-1]-value[-1]) < 1e-10
        if abs(saved[-2]-value[-2])>1e-7:
            corrections.append([n,name,*saved,*value,int(np.sum(np.abs(spectrum-value[-1])<1e-8))])
            out.append(f'{n} {name} {value.tolist()}')
        else:
            out.append(f'{n} {name} {saved.tolist()}')

assert len(out)==14 and [(c[0],c[1]) for c in corrections]==[(n,'translation') for n in range(5,9)]
with open("results/corrections.csv","w",newline="") as f:
    import csv
    w=csv.writer(f)
    w.writerow(["N","selector","previous_second","previous_largest","second_with_multiplicity","largest","multiplicity_at_1e-8"])
    w.writerows(corrections)
Path("results/spectral_probe_results.corrected.txt").write_text("\n".join(out)+"\n")
