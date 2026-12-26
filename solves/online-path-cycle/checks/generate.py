"""Produce untrusted packed data. All identities must be proved in Cert.lean."""
from independent import deal, coeff, paths, key
from pathlib import Path
import sys
if not __debug__: raise SystemExit("Run without -O")
sys.path.insert(0,'.')
from witnesses import solve
def unit(n,i):return [int(j==i) for j in range(n)]

def pack(vals,n):
    s=0
    for i,v in enumerate(vals):
        assert 0<=v<1<<n
        s|=v<<(i*n)
    return s

def cert(X):
    recovery=[]
    for i in range(7):
        Y=X[i]+X[(i+1)%7]
        W=solve(list(zip(*Y)),[unit(4,i) for i in range(53)])
        recovery.append(pack([x for col in zip(*W) for x in col],7))
    privacy=[]
    for g in [[0,2,4],[0,2,5],[0,3,5],[1,3,5],[1,3,6],[1,4,6],[2,4,6]]:
        Z=[r for i in g for r in X[i]]
        W=solve([r[4:] for r in Z],[r[:4] for r in Z])
        privacy.append(pack([x for row in W for x in row],32))
    return pack(recovery,392)+(pack(privacy,6272)<<2744)

def table(data,tag):
    def tree(items):
        if len(items)==1:
            return '0x%x'%items[0][1]
        mid=len(items)//2
        return f'(if k < {items[mid][0]} then {tree(items[:mid])} else {tree(items[mid:])})'
    lines=[]
    def sub(items):
        if len(items)<=12:return tree(items)
        mid=len(items)//2
        val=f'(if k < {items[mid][0]} then {sub(items[:mid])} else {sub(items[mid:])})'
        nm=tag+str(len(lines))
        lines.append(f'def {nm} (k : ℕ) : ℕ := {val}\n')
        return f'({nm} k)'
    v=sub(sorted(data.items()))
    return ''.join(lines)+f'def {tag} (k : ℕ) : ℕ := {v}\n'

rows={}; certificates={}
for p in paths():
    X=[list(map(coeff,y)) for y in deal(p)]
    for i,share in enumerate(X):
        n,b=key(p,i)
        v=pack([c for row in share for c in row],32)
        assert rows.setdefault(b*7+n,v)==v
    certificates[sum(a*6**(5-i) for i,a in enumerate(p[:-1]))]=cert([X[i] for i in p])
assert len(rows)==913 and len(certificates)==720
with open('../proof/Tables.lean','w') as f:
    f.write('import Cert\nnamespace Seven\nset_option maxRecDepth 4096\nset_option maxHeartbeats 4000000\n')
    f.write(table(rows,'tab'))
    f.write('def data : Data := fun a => tab (7*a.2+a.1)\n')
    f.write(table(certificates,'witness'))
    f.write('end Seven\n')
