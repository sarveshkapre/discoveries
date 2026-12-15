"""Check coordinate isomorphisms of packings and reconstruct symmetric exchanges."""
import argparse
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path


def load(path):
    return sorted(int(x,16) for x in path.read_text().split() if x!='$BASE=16')


def save(path,words):
    path.write_text('$BASE=16\n'+''.join(f'{w:x}\n' for w in sorted(words)))


def transform(w,p):
    v=0
    while w:
        b=w&-w
        v |= 1<<p[b.bit_length()-1]
        w ^= b
    return v


def graph(n,words):
    vertices=[[] for _ in range(n+len(words))]
    for i,w in enumerate(words,n):
        for x in range(n):
            if w>>x&1:
                vertices[i].append(x)
                vertices[x].append(i)
    return vertices


def maps(n,left,right):
    if len(left)!=len(right):return
    gl,gr=graph(n,left),graph(n,right)
    target=set(right)
    def refine(p,q):
        while True:
            table={}
            def step(colors,g):
                out=[]
                for i,c in enumerate(colors):
                    k=(c,tuple(sorted(colors[j] for j in g[i])))
                    out.append(table.setdefault(k,len(table)))
                return out
            a,b=step(p,gl),step(q,gr)
            if Counter(a)!=Counter(b):return None,None
            if len(set(a))==len(set(p)):return a,b
            p,q=a,b
    def search(p,q):
        p,q=refine(p,q)
        if p is None:return
        cells=defaultdict(list)
        for i,c in enumerate(p[:n]):cells[c].append(i)
        unresolved=[v for v in cells.values() if len(v)>1]
        if not unresolved:
            lookup={c:i for i,c in enumerate(q[:n])}
            f=tuple(lookup[c] for c in p[:n])
            if {transform(w,f) for w in left}==target:yield f
            return
        x=min(unresolved,key=len)[0]
        for y,c in enumerate(q[:n]):
            if c==p[x]:
                a,b=p[:],q[:]
                a[x]=b[y]=max(p)+1
                yield from search(a,b)
    colors=[0]*n+[1]*len(left)
    yield from search(colors,colors)


def cycle_type(p):
    taken=set();lengths=[]
    for x in range(len(p)):
        if x in taken:continue
        j=x;k=0
        while j not in taken:
            taken.add(j);k+=1;j=p[j]
        lengths.append(k)
    return tuple(sorted(lengths))


def develop(w,p):
    orbit={w}
    v=transform(w,p)
    while v not in orbit:
        orbit.add(v);v=transform(v,p)
    return orbit


def inspect(words,p,path,directory):
    old=[];seen=set()
    for w in sorted(words):
        if w not in seen:
            orbit=develop(w,p)
            old.append(orbit);seen.update(orbit)
    if seen!=set(words):raise ValueError('permutation does not preserve seed')
    reps=[words];hist=Counter()
    for i,line in enumerate(path.read_text().splitlines(),1):
        mask,*new=map(lambda x:int(x,16),line.split())
        result=set().union(*(o for j,o in enumerate(old) if not mask>>j&1))
        for w in new:
            orb=develop(w,p)
            if orb&result:raise ValueError('duplicate reconstructed orbit')
            result.update(orb)
        result=sorted(result)
        if any(w.bit_count()!=6 or w>>58 for w in result) or any((a&b).bit_count()>1 for a,b in combinations(result,2)):
            raise ValueError('invalid packing')
        which=next((j for j,w in enumerate(reps) if next(maps(58,w,result),None) is not None),None)
        if which is None:
            which=len(reps);reps.append(result)
            save(directory/f'seed58-representative-{which}.txt',result)
        hist[len(result),which]+=1
    print('verified counts by (size,isomorphism class)',dict(hist))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed',type=Path)
    parser.add_argument('permutation',type=Path)
    parser.add_argument('--exchanges',type=Path)
    parser.add_argument('--directory',type=Path)
    a=parser.parse_args()
    words=load(a.seed)
    if a.exchanges:
        inspect(words,tuple(map(int,a.permutation.read_text().split())),a.exchanges,a.directory)
    else:
        autos=list(maps(58,words,words))
        elements=[p for p in autos if 6 in cycle_type(p)]
        p=min(elements)
        def conjugate(g):
            inv=[0]*58
            for i,j in enumerate(g):inv[j]=i
            return tuple(g[p[inv[x]]] for x in range(58))
        print('automorphisms',len(autos),'containing a six-cycle',len(elements),
              'conjugates',len({conjugate(g) for g in autos}),'type',dict(Counter(cycle_type(p))))
        a.permutation.write_text(' '.join(map(str,p))+'\n')
