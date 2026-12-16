"""For a signed layer profile, solve its remaining point phases over F_3.

Two coordinates in different layers have an oriented phase difference. The
parities of full-cycle coordinates are fixed; their residues modulo three
determine the exact difference orbit. Each layer-pair/parity class requires
one, two or three distinct residues. Their sum and distinctness fix the set.
"""
import argparse
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
from sixfold_skeleton import group,orbit,pairs,shift
from sixfold_lift import decode


def required(short):
    used = pairs(short)
    result = defaultdict(list)
    for x,y in combinations(range(57),2):
        if group(x)==group(y) or (x,y) in used:
            continue
        scope = {tuple(sorted((shift(x,k),shift(y,k)))) for k in range(6)}
        if len(scope)!=6 or not scope.isdisjoint(used):
            raise ValueError('not a full residual orbit')
        used.update(scope)
        i,j=x//6,y//6
        if i!=j:
            bucket=(i,j,(y-x)%2 if j<9 else -1)
            result[bucket].append((y-x)%3)
    if any(len(v)!=len(set(v)) for v in result.values()):
        raise ValueError('residues must distinguish pair orbits within each bin')
    return result


def linear_problem(rows,signs,bins):
    slots=[]
    edges=defaultdict(list)
    inequalities=[]
    # Coordinate zero in each block has residue zero. The five others become variables.
    for r,row in enumerate(rows):
        block=[]
        for layer,num in enumerate(row):
            if layer<9:
                d=signs[r][layer]
                if (num+d)%2 or abs(d)>num:
                    raise ValueError('invalid signed profile entry')
                parity=[0]*((num+d)//2)+[1]*((num-d)//2)
            else:
                parity=[-1]*num
            for p in parity:
                var=5*r+len(block)-1 if block else -1
                block.append((layer,p,var))
        if len(block)!=6:raise ValueError('wrong row size')
        slots.append(block)
        for (i,p,u),(j,q,v) in combinations(block,2):
            if i==j:
                inequalities.append(((v,1),(u,-1)))
            else:
                edges[i,j,(q-p)%2 if j<9 else -1].append((v,u))
    if {k:len(v) for k,v in edges.items()}!={k:len(v) for k,v in bins.items()}:
        raise ValueError('signed Gram counts do not match the pair bins')
    equations=[]
    for k,local in edges.items():
        terms=[(variable,c) for v,u in local for variable,c in ((v,1),(u,-1))]
        equations.append((terms,sum(bins[k])%3))
        for (v,u),(b,a) in combinations(local,2):
            inequalities.append(((v,1),(u,-1),(b,-1),(a,1)))
    return slots,equations,inequalities


def reduce_system(equations,inequalities):
    pivots={}
    def encode(terms,rhs):
        row=[0]*76
        for v,c in terms:
            if v!=-1:row[v]=(row[v]+c)%3
        row[75]=(-rhs)%3
        return row
    for terms,rhs in equations:
        row=encode(terms,rhs)
        for i in sorted(pivots):
            a=row[i]
            if a:row=[(x-a*y)%3 for x,y in zip(row,pivots[i])]
        pivot=next((i for i in range(75) if row[i]),None)
        if pivot is None:
            if row[-1]:return None
            continue
        if row[pivot]==2:row=[(2*x)%3 for x in row]
        for i,other in list(pivots.items()):
            a=other[pivot]
            if a:pivots[i]=[(x-a*y)%3 for x,y in zip(other,row)]
        pivots[pivot]=row
    free=[i for i in range(75) if i not in pivots]
    reduced=set()
    for terms in inequalities:
        row=encode(terms,0)
        for i in pivots:
            a=row[i]
            if a:row=[(x-a*y)%3 for x,y in zip(row,pivots[i])]
        vals=tuple(row[i] for i in free)+(row[-1],)
        first=next((x for x in vals[:-1] if x),0)
        if not first:
            if vals[-1]==0:return None
        else:
            if first==2:vals=tuple(2*x%3 for x in vals)
            reduced.add(vals)
    return free,pivots,reduced


def avoid(forms,dim,budget):
    nodes=0
    # A clause is an affine linear form that must be nonzero modulo three.
    clauses=[({i:a for i,a in enumerate(row[:-1]) if a},row[-1]) for row in forms]
    def visit(current,values):
        nonlocal nodes
        nodes+=1
        if budget and nodes>budget:raise TimeoutError
        domains={}; tally=Counter()
        for coeff,c in current:
            if not coeff:
                if c==0:return None
                continue
            if len(coeff)==1:
                i,a=next(iter(coeff.items()))
                domain=domains.setdefault(i,{0,1,2})
                domain.discard((-c*a)%3)
                if not domain:return None
            weight=100//len(coeff)
            for i in coeff:tally[i]+=weight
        if not tally:return values
        i=min(tally,key=lambda j:(len(domains.get(j,(0,1,2))),-tally[j]))
        for value in sorted(domains.get(i,(0,1,2))):
            children=[]
            for terms,c in current:
                if i in terms:
                    terms=terms.copy()
                    c=(c+terms.pop(i)*value)%3
                    if not terms:
                        if c==0:break
                        continue
                children.append((terms,c))
            else:
                ans=visit(children,{**values,i:value})
                if ans is not None:return ans
        return None
    try:result=visit(clauses,{})
    except TimeoutError:return 'capped',nodes,None
    return ('impossible',nodes,None) if result is None else ('witness',nodes,[result.get(i,0) for i in range(dim)])


def solve(short,bins,rows,signs,budget):
    slots,equations,inequalities=linear_problem(rows,signs,bins)
    reduced=reduce_system(equations,inequalities)
    if reduced is None:return 'linear',0,0,None
    free,pivots,forms=reduced
    status,nodes,values=avoid(forms,len(free),budget)
    if values is None:return status,len(free),nodes,None
    z=[0]*75
    for i,value in zip(free,values):z[i]=value
    for i,row in pivots.items():z[i]=(-row[-1]-sum(row[j]*z[j] for j in free))%3
    expanded=list(short)
    for block in slots:
        word=[]
        for layer,p,var in block:
            residue=0 if var==-1 else z[var]
            phase=residue if p<0 or residue%2==p else residue+3
            word.append(layer*6+phase)
        expanded.extend(orbit(word))
    if len(expanded)!=101 or len(set(expanded))!=101 or len(pairs(expanded))!=1515:
        raise AssertionError('failed full 57-point witness validation')
    if any(len(b)!=6 or len(set(map(group,b)))!=6 for b in expanded):
        raise AssertionError('failed full group check')
    return status,len(free),nodes,expanded


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['skeletons','matrices','signs','witness']:p.add_argument(name,type=Path)
    p.add_argument('--budget',type=int,default=100000)
    a=p.parse_args()
    skeletons=[decode(s) for s in a.skeletons.read_text().splitlines()]
    matrices=[list(map(int,l.split())) for l in a.matrices.read_text().splitlines()]
    bins={};statuses=Counter();dims=Counter();nodes=0
    for line in a.signs.read_text().splitlines():
        matrix,*sg=map(int,line.split())
        skeleton,*cells=matrices[matrix-1]
        if skeleton not in bins:bins[skeleton]=required(skeletons[skeleton-1])
        rows=[cells[i:i+10] for i in range(0,150,10)]
        signs=[sg[i:i+9] for i in range(0,135,9)]
        status,dim,n,words=solve(skeletons[skeleton-1],bins[skeleton],rows,signs,a.budget)
        statuses[status]+=1;dims[dim]+=1;nodes+=n
        if words:
            a.witness.write_text('$BASE=16\n'+''.join(f'{sum(1<<x for x in b):x}\n' for b in words))
            break
    print('statuses',dict(statuses),'reduced dimensions',dict(dims),'nodes',nodes)
