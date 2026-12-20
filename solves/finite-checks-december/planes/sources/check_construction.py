"""Evaluate the published word table on explicit projective planes including PG(2,16)."""
from itertools import product
from pathlib import Path
import json

POINT=(24,20,18,17,47,8,4,2,1,16,0)
LINE=(20,24,17,18,47,4,8,1,2,16,0)


def fire(x,y):
    a=[bool((x|y)&(1<<k)) for k in range(6)]
    return a[4] and (a[5] or (a[0] and a[1]) or (a[2] and a[3]))


def field(q):
    if q not in (4,8,16):
        assert q>=2 and all(q%p for p in range(2,int(q**0.5)+1))
        return (lambda a,b: (a+b)%q), (lambda a,b: a*b%q)
    poly={4:7,8:11,16:19}[q]
    def mult(a,b):
        p=0
        while b:
            if b&1:p^=a
            b>>=1;a<<=1
            if a&q:a^=poly
        return p
    assert all({mult(a,b) for b in range(q)}==set(range(q)) for a in range(1,q))
    return (lambda a,b:a^b),mult


def check(q):
    add,mult=field(q)
    coords=[(1,a,b) for a,b in product(range(q),repeat=2)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    table=[]
    for x in coords:
        row=0
        for i,y in enumerate(coords):
            dot=add(add(mult(x[0],y[0]),mult(x[1],y[1])),mult(x[2],y[2]))
            if dot==0:row |= 1<<i
        table.append(row)
    assert all(r.bit_count()==q+1 for r in table)
    n=len(coords);base=0
    ps=[i for i,r in enumerate(table) if r>>base&1][:4]
    apex=next(i for i,r in enumerate(table) if not r>>base&1)
    ps.append(apex)
    ls=[]
    for p in ps[:4]:
        m=table[p]&table[apex]; assert m.bit_count()==1
        ls.append(m.bit_length()-1)
    ls.append(base)
    def site(v,center,inc):
        if v in center:return center.index(v)
        touched=[k for k in range(5) if inc(k)]
        assert len(touched)<=1
        return 5+touched[0] if touched else 10
    pw=[POINT[site(i,ps,lambda k:table[i]>>ls[k]&1)] for i in range(n)]
    lw=[LINE[site(j,ls,lambda k:table[ps[k]]>>j&1)] for j in range(n)]
    yes=0
    for i,row in enumerate(table):
        actual=sum(1<<j for j,l in enumerate(lw) if fire(pw[i],l))
        expected=row if i in ps else row & sum(1<<j for j in ls)
        assert actual==expected
        yes+=actual.bit_count()
    assert yes==10*(q+1)-12
    return {'q':q,'cells':n*n,'accepted_incidences':yes,'false_positives':0}


if __name__=='__main__':
    from sys import argv
    rows=[check(q) for q in (3,4,5,7,8,11,13,16,17,19,23,31)]
    print('explicit planes',len(rows),'cells',sum(r['cells'] for r in rows),'zero false positives')
    Path(argv[1]).write_text(json.dumps(rows,indent=2)+'\n')
