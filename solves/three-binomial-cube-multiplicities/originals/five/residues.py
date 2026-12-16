"""Two homogeneous certificates for every indicated 11-distinct-node residue diagram."""
from itertools import combinations
from math import prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'residue-sieve'))
from shared import pair_certificate

# A homogeneous form is stored by powers of its last two variables.
def times(a,b,p):
    c={}
    for (i,j),v in a.items():
        for (k,l),w in b.items():
            key=i+k,j+l
            c[key]=(c.get(key,0)+v*w)%p
    return c


def combination(terms,p):
    c={}
    for scale,a in terms:
        for key,v in a.items():
            c[key]=(c.get(key,0)+scale*v)%p
    return c


def aggregate(p, grids, nodes):
    h={}
    for s in nodes:
        q=pow(prod(s-t for t in nodes if t!=s)%p,-1,p)
        h[s]={(0,0):q,(1,0):q*s%p,(0,1):q*s*s%p}
    a,b,c=([h[s] for s in arm] for arm in grids)
    fs=[]
    def quad(u,v,w,z,k):
        fs.append((2,combination([(1,times(u,v,p)),(-k,times(w,z,p))],p)))
    for v in [a,b,c]:
        quad(v[2],v[2],v[1],v[3],3)
    quad(c[1],c[1],c[0],c[2],3)
    quad(c[1],c[2],c[0],c[3],9)
    def triple(u,v,w):
        return times(times(u,v,p),w,p)
    fs.append((3,combination([(3,triple(a[0],a[2],b[2])),(-1,triple(a[1],a[1],b[2])),
                              (-1,triple(b[1],b[1],a[2]))],p)))
    for d in range(3,8):
        cols=[(i,j) for i in range(d+1) for j in range(d+1-i)]
        ids={v:i for i,v in enumerate(cols)}
        basis={}
        for e,f in fs:
            for u,v in [(i,j) for i in range(d-e+1) for j in range(d-e+1-i)]:
                row=[0]*len(cols)
                for (i,j),aij in f.items():
                    row[ids[u+i,v+j]]=aij
                for i,value in enumerate(row):
                    if value:
                        if i not in basis:
                            m=pow(value,-1,p)
                            basis[i]=[t*m%p for t in row[i:]]
                            break
                        row[i:]=[(a-value*b)%p for a,b in zip(row[i:],basis[i])]
        if len(basis)==len(cols):
            return True
    return False


def main(primes):
    for p in primes:
        count=0
        for r in range(2,p):
            for c,d in combinations([i for i in range(2,p) if i!=r],2):
                arms=[(0,1),(0,r),(c,d)]
                grids=[tuple(((3-j)*a+j*b)%p for j in range(4)) for a,b in arms]
                nodes=set().union(*grids)
                if len(nodes)!=11:
                    continue
                ok=pair_certificate(p,arms[0],arms[2],arms[1]) or pair_certificate(p,arms[1],arms[2],arms[0])
                if not ok or not aggregate(p,grids,nodes):
                    raise AssertionError((p,arms))
                count+=1
        print(f'prime {p}: {count} normalized diagrams, both certificates passed',flush=True)


if __name__=='__main__':
    main([11,13,17,19,23,29,31])
