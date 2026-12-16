"""Regenerate two disjoint prime certificates for the height-10000 bound."""
import argparse
from ast import literal_eval
from pathlib import Path
from tempfile import TemporaryDirectory
import numpy as np

from replay import gp, read_sources, quote, rows

PRIMES = {
    "first": (191,193,197,199,211,223,227,229,233,239,241,251,
              257,263,269,271,277,281,283,293,307,311,313,317),
    "second": (331,337,347,349,353,359,367,373,379,383,
               389,397,401,409,419,421,431,433,439,443),
}
SMALL = {(-1,1),(-2,1),(-3,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),
         (-3,2),(3,2),(5,2),(4,3),(5,3),(6,5)}

def common_residues(polys, p, transpose):
    # Each dot product is reduced before the next. At the largest prime,
    # length * (p-1)^2 is much smaller than 2^63.
    fields=[]
    def powers(n):
        return np.array([[pow(t,j,p) for j in range(n)] for t in range(p)],dtype=np.int64)
    for h in polys:
        shape=tuple(max(t[j] for t in h)+1 for j in range(3))
        a=np.zeros(shape,dtype=np.int64)
        for i,j,k,c in h:
            a[i,j,k]=c%p
        if transpose:
            a=a.transpose(1,0,2)
            # Horner specialization in r, using all coefficient slices.
            R=np.arange(p,dtype=np.int64)
            plane=np.zeros((*a.shape[:2],p),dtype=np.int64)
            for k in range(a.shape[2]-1,-1,-1):
                plane=(plane*R+a[:,:,k,None])%p
        else:
            plane=a@powers(a.shape[2]).T%p
        fields.append((plane,powers(a.shape[0]),powers(a.shape[1])))
    pairs=[]
    for k in range(p):
        keep=np.ones((p,p),dtype=bool)
        for h,px,py in fields:
            keep &= ((px@h[:,:,k].copy()%p)@py.T%p)==0
        pairs.append(np.argwhere(keep.T if transpose else keep).tolist())
    return pairs

def base(directory):
    libs=read_sources("eliminants.gp","infinity.gp","finite_locus.gp","sieve.gp")
    paths=','.join(f'read({quote(directory/f"H{i}.bin")})' for i in (2,3,4))
    return libs+f'\nH=[{paths}];\n'

def class_table(directory,group,edge_file):
    h=[rows(directory/f"H{i}.terms") for i in (2,3,4)]
    header=base(directory)+f'D=read({quote(edge_file)});infcheck=infprog(H[1..2]);\n'
    table={}
    for p in PRIMES[group]:
        pairs=common_residues(h,p,group=="second")
        output=gp(header+f'S={pairs};print(broad(D,infcheck,{p},S));')
        table[p]=set(literal_eval(output.strip()))
        print(f'{p} {sorted(table[p])}',flush=True)
    return table

def census(table,height=10000):
    masks={}
    for p,residues in table.items():
        masks[p]=np.array([[q!=0 and i*pow(q,-1,p)%p in residues for i in range(p)]
                           for q in range(p)],dtype=bool)
    order=sorted(table,key=lambda p:-len(table[p])/p)
    total=0
    residual=set()
    for q in range(1,height+1):
        n=np.arange(q,height+1)
        n=n[np.gcd(n,q)==1]
        n=np.concatenate((-n,n))
        total+=len(n)
        for p in order:
            if not len(n):break
            if q%p:n=n[~masks[p][q%p,n%p]]
        residual.update((int(a),q) for a in n)
    if total!=60794972 or residual!=SMALL:
        raise AssertionError((total,sorted(residual)))
    print(f'{total} signed reduced ratios; {len(residual)} exceptional ratios',flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("group",choices=tuple(PRIMES))
    args=parser.parse_args()
    directory=args.directory.resolve()
    with TemporaryDirectory() as d:
        edges=Path(d)/"edges.bin"
        gp(base(directory)+f'D=all_edge_rows(H);writebin({quote(edges)},D);')
        census(class_table(directory,args.group,edges))
if __name__=="__main__":
    main()
