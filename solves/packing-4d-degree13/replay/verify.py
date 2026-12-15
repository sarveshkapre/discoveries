"""Independent replay of the degree-13 four-dimensional lattice bound.

Usage: python verify.py ThreePointSpherePacking.tar [--strengthened].
Requires python-flint 0.8.0.
The MIT tar is treated as data, including its Julia index files. No archive code
is executed. Uses the Fourier transform of a Gaussian times a polynomial via
the Laplacian in eight Cartesian variables. All certificate arithmetic uses Arb.
"""
import argparse
import hashlib
from collections import defaultdict
from decimal import Decimal, localcontext
from functools import cache
from math import comb, factorial
import re
import struct
import tarfile
from pathlib import Path

from flint import arb, arb_mat, ctx


FILES = {
    "indices-13.jls": "bab8ce29ab11524dea508253a83fdbfca06a0d1ce2f37a026133d4da21c37340",
    "pivots-4-13.jls": "61fb12505c6b1af6130efaac1660d054942ce91d7e9445ef3fbf662eb52d935e",
    "4-13-1024-2-300-1e-20-0.5-4.000102455.sdpa-out": "670ebc497a3843145a5b394880bdddd7b0da84c9813422cd8f52d9ab08be0a2c"
}
ALT_FILES = {
    "indices-13.jls": "29c53bda8431729a68e91a42ce81c4088d81d147107b5dacbaaa7eb96fc5a190",
    "pivots-4-13.jls": "1251f52691bfa0ec16c2ede79755029df199bfced840c5ba433557f8efa7ba25",
    "4-13-1024-2-300-1e-20-0.5-4.00010124348335258054.sdpa-out": "c830f63d5034c2ee0c1c7f88b12302503a29add786831e3c80ecd99d63abd69e"
}
ZERO = (0, 0, 0)
# Polynomials in s = |x|²+|y|², w = |x|² |y|², t = <x,y>².
P_MULT = [
    {ZERO: -1},
    {(0,1,0):-1,(1,0,0):1,ZERO:-1},
    {(1,0,0):-1,ZERO:2},
    {(2,0,0):-1,(1,0,0):2,ZERO:-1,(0,0,1):4},
    {(0,1,1):-1,(0,0,2):1},
]
Q_MULT = [{ZERO:1},{(1,0,0):1},{(0,1,0):1},{(0,1,1):1,(0,0,2):-1}]
def strengthened_multipliers():
    # A=u+4v-1, B=4u+v-1. The additional generators arise from
    # |x ± 2y| and |2x ± y|; A²-16t and B²-16t are nonnegative.
    squared_sum={(2,0,0):17, (0,1,0):-18, (1,0,0):-10, ZERO:2}  # A²+B²
    product={(2,0,0):4, (0,1,0):9, (1,0,0):-5, ZERO:1}        # AB
    sum_mult={m:-c for m,c in squared_sum.items()}
    sum_mult[0,0,1]=32
    prod_mult=defaultdict(int)
    for m,c in product.items():
        for k,d in product.items():
            prod_mult[shift(m,k)]-=c*d
    for m,c in squared_sum.items():
        prod_mult[shift(m,(0,0,1))]+=16*c
    prod_mult[0,0,2]-=256
    return [sum_mult,dict(prod_mult)]


def read_data(path, strengthened):
    out=[]
    with tarfile.open(path) as archive:
        for name, digest in (ALT_FILES if strengthened else FILES).items():
            directory="latticethreepointaltdata" if strengthened else "latticethreepointdata"
            member = archive.getmember("ThreePointSpherePacking/"+directory+"/"+name)
            assert member.isfile() and member.size < 55_000_000
            data = archive.extractfile(member).read()
            assert hashlib.sha256(data).hexdigest() == digest
            out.append(data)
    return out


def read_indices(data,strengthened):
    expected = ("374a4c0d040000001510501f4e9b44020000000008e0f8" if strengthened
                else "374a4c0a040000001510501f4e9b44020000000008e0f3")
    assert data[:23].hex() == expected
    idx, cursor = [], 23
    for _ in range(25 if strengthened else 20):
        assert data[cursor:cursor+3] == b'\x15\x00\x08'
        tag=data[cursor+3]
        if tag == 0x31:
            n=struct.unpack_from('<I', data, cursor+4)[0]
            cursor+=8
        else:
            assert tag == 0xec
            n=13
            cursor+=4
        vals=struct.unpack_from(f'<{n}q',data,cursor)
        assert vals==tuple(sorted(set(vals))) and vals[0]>=1
        idx.append([i-1 for i in vals])
        cursor+=8*n
    assert cursor==len(data)
    return idx


def read_pivots(data):
    assert data[:12].hex()=='374a4c0d0400000015000831'
    n,=struct.unpack_from('<I',data,12)
    vals=struct.unpack(f'<{n}q',data[16:])
    assert vals==tuple(sorted(set(vals))) and vals[0]>=1
    return {v-1:i for i,v in enumerate(vals)}


def read_blocks(blob, dimensions):
    main=blob.split(b'yMat =',1)[1].split(b'    main loop time',1)[0].strip()
    blocks=[]
    for raw,size in zip(main[1:-1].strip().split(b'}\n{'), dimensions,strict=True):
        rows=[]
        for ln in raw.strip().splitlines():
            cells=ln.strip(b' {},\r\n').split(b',')
            assert len(cells)==size and all(re.fullmatch(rb'[+-][\d.]+e[+-]\d+',s.strip()) for s in cells)
            rows.append([arb(s.strip().decode()).mid() for s in cells])
        assert len(rows)==size
        for i in range(size):
            for j in range(i):
                assert rows[i][j]==rows[j][i]
        blocks.append(rows)
    return blocks


def shift(a,b):
    return tuple(i+j for i,j in zip(a,b))


@cache
def factors(group,odd,strengthened):
    poly=(P_MULT+(strengthened_multipliers() if strengthened else [])+Q_MULT)[group]
    if not odd:
        return poly
    # (|x|² - |y|²)² = s² - 4w
    ans=defaultdict(int)
    for mon,c in poly.items():
        ans[shift(mon,(2,0,0))]+=c
        ans[shift(mon,(0,1,0))]-=4*c
    return {m:c for m,c in ans.items() if c}


def degree(mon):
    a,b,k=mon
    return a+2*b+2*k


def laplacian(mon):
    # Delta_x+Delta_y for x,y in R^4, applied to s^a w^b t^k.
    a,b,k=mon
    if a:
        yield (a-1,b,k), 4*a*(4+a-1+4*(b+k))
    if b:
        yield (a+1,b-1,k), 2*b*(4+2*b-2+4*k)
    if k:
        yield (a+1,b,k-1), 2*k*(2*k-1)


@cache
def fourier(mon):
    # F[P e^(-pi |.|²)](z) = e^(-pi |z|²) (exp(Delta/(4pi))P)(-iz).
    term={mon:1}
    out={}
    for order in range(degree(mon)+1):
        scale=FOURIER_FACTORS[order]*((-1)**(degree(mon)-order))
        out.update({k:scale*c for k,c in term.items()})
        new=defaultdict(int)
        for k,c in term.items():
            for jj,d in laplacian(k):
                new[jj]+=c*d
        term=new
    return out


def add_at(dest,key,value):
    if key in dest:
        dest[key]+=value
    else:
        dest[key]=value


def coeffs_for(kind,coeffs,strengthened):
    """Generate each polynomial identity; symmetry is exact in (s,w,t)."""
    result={}
    if kind in ('p','q'):
        for mon,c in coeffs.items():
            if kind=='q':
                add_at(result,('F',mon),-c)
                if mon==ZERO:
                    add_at(result,'norm',c)
            else:
                for m,a in fourier(mon).items():
                    add_at(result,('F',m),a*c)
                a,b,k=mon
                if b==k==0:
                    add_at(result,('axis',a),c)
                add_at(result,('diag',degree(mon)),c*(2**a))
                if strengthened:
                    add_at(result,('double',degree(mon)),c*(5**a)*(4**(b+k)))
                if mon==ZERO:
                    add_at(result,'obj',c)
    else:
        for deg,c in coeffs.items():
            add_at(result,(kind,deg+1),c)
            add_at(result,(kind,deg),-c)
    return result


def variable_stream(indices,blocks,strengthened):
    sos_degrees=[0,1,1,1,2]+([1,2] if strengthened else [])+[0,1,1,2]
    nsos=2*len(sos_degrees)
    for block,(inds,gram) in enumerate(zip(indices,blocks,strict=True)):
        if block<nsos:
            level=sos_degrees[block//2]+block%2
            basis=[(a,b,k) for k in range(14) for b in range(14) for a in range(14)
                   if a+2*b+2*k<=13-level]
            basis=[basis[i] for i in inds]
            kind='p' if block<nsos-8 else 'q'
            mult=factors(block//2,block%2,strengthened)
        else:
            assert inds==list(range(13))
            kind=('axis','diag','double')[block-nsos]
        for j in range(len(inds)):
            for i in range(j+1):
                factor=1 if i==j else 2
                if block<nsos:
                    total=shift(basis[i],basis[j])
                    coeffs={shift(total,m):v*factor for m,v in mult.items()}
                else:
                    coeffs={i+j:factor}
                yield block,i,j,kind,coeffs,gram[i][j]


def cholesky(block):
    n=len(block)
    # Exact algebra over outward-rounded intervals, so positivity of all
    # diagonal pivots certifies positive definiteness for every matrix in the box.
    chol=[[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            a=block[i][j]
            for k in range(j):
                a=a-chol[i][k]*chol[j][k]
            if i==j:
                if not a>0:
                    verdict='negative' if a<0 else 'undecided'
                    raise ArithmeticError(f'{verdict} pivot {i+1} of {n}')
                chol[i][j]=a.sqrt()
            else:
                chol[i][j]=a/chol[j][j]
    return min(float(chol[i][i].lower()) for i in range(n))


def main(argv=None, on_certificate=None):
    global FOURIER_FACTORS
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('--bits',type=int,default=768)
    parser.add_argument('--strengthened',action='store_true',help='replay the strengthened bound in Table 6.3')
    parser.add_argument('--objective',type=Decimal,help='test an explicit decimal objective')
    parser.add_argument('--probe',action='store_true',help='test smaller objectives along the stored pivot direction')
    args=parser.parse_args(argv)
    if args.probe and args.objective is not None:
        parser.error('Choose --probe or --objective')
    if not __debug__:
        raise RuntimeError('Verification requires assertions. Run without -O.')
    ctx.prec=args.bits
    ctx.threads=4
    strong=args.strengthened
    FOURIER_FACTORS=[1/((4*arb.pi())**j*factorial(j)) for j in range(27)]
    idx,piv,sol=read_data(args.archive,strong)
    indices=read_indices(idx,strong)
    pivots=read_pivots(piv)
    blocks=read_blocks(sol,list(map(len,indices)))
    print('Read block dimensions:',list(map(len,indices)), flush=True)
    columns=[None]*len(pivots)
    pos=[]
    total={k:{} for k in ('p','q','axis','diag','double')}
    for index,(block,i,j,kind,terms,value) in enumerate(variable_stream(indices,blocks,strong)):
        for m,c in terms.items():
            add_at(total[kind],m,value*c)
        if index in pivots:
            columns[pivots[index]]=coeffs_for(kind,terms,strong)
            pos.append((block,i,j))
    assert len(pos)==len(pivots) and all(c is not None for c in columns)
    lhs={}
    for kind,co in total.items():
        for row,v in coeffs_for(kind,co,strong).items():
            add_at(lhs,row,v)
    print('Gram evaluations p(0), q(0):',total['p'][ZERO],total['q'][ZERO],flush=True)
    reference=Decimal('4.00010124348335258054' if strong else '4.000102455')
    rhs={'norm':arb(1),'obj':arb(str(reference))}
    rows=list(lhs)
    print('Constraints/pivots:',len(rows),len(pivots),flush=True)
    assert len(rows)==len(pivots)
    rowindex={r:i for i,r in enumerate(rows)}
    mat=arb_mat(len(rows),len(rows))
    residual=arb_mat(len(rows),2)
    for j,column in enumerate(columns):
        for r,v in column.items():
            mat[rowindex[r],j]=v
    for i,r in enumerate(rows):
        residual[i,0]=rhs.get(r,0)-lhs[r]
    residual[rowindex['obj'],1]=1
    print('Largest initial residual:',max(float(abs(residual[i,0]).upper()) for i in range(len(rows))),flush=True)
    print('Solving interval correction...',flush=True)
    correction=mat.solve(residual,algorithm="lu")
    print('Largest correction:',max(float(abs(correction[j,0]).upper()) for j in range(len(rows))),flush=True)
    archived=[blocks[b][i][k] for b,i,k in pos]

    def check(target):
        shift_amount=arb(str(target-reference))
        for j,(block,i,k) in enumerate(pos):
            val=archived[j]+correction[j,0]+shift_amount*correction[j,1]
            blocks[block][i][k]=blocks[block][k][i]=val
        lows=[]
        for count,block in enumerate(blocks,1):
            try:
                lows.append(cholesky(block))
            except ArithmeticError as error:
                print(f'Objective {target}, block {count}: {error}',flush=True)
                return False
        volume=arb.pi()**2/32
        bound=volume*arb(str(target)).sqrt()
        print(f'Objective {target}: all {len(lows)} Gram blocks certified positive definite; '
              f'smallest Cholesky diagonal lower bound (approx): {min(lows)}',flush=True)
        print('Certified density enclosure:',bound.str(65),flush=True)
        print('Gap above pi²/16:',(bound-2*volume).str(50),flush=True)
        if on_certificate is not None:
            on_certificate(target, strong, indices, blocks)
        return True

    with localcontext() as context:
        context.prec=120
        aim=reference if args.objective is None else args.objective
        if not check(aim):
            raise SystemExit('This objective was not certified on the pivot line.')
        if args.probe:
            # First bracket change of definiteness, then bisect the decrement.
            low=Decimal(0)
            high=Decimal('1e-7')
            if check(reference-high):
                raise RuntimeError('Probe cap passed; choose a broader interval.')
            trial=high/10000
            while not check(reference-trial):
                high=trial
                trial=trial/10000
                if trial<Decimal('1e-70'):
                    raise RuntimeError('Increase precision or use a different feasible direction.')
            low=trial
            # Geometric bisection of the initial four-decade bracket.
            for _ in range(9):
                trial=(low*high).sqrt()
                if check(reference-trial):
                    low=trial
                else: high=trial
            print(f'Pivot-line decrement bracket: pass {low}, first outside/unverified {high}.',flush=True)

if __name__=='__main__':
    main()
