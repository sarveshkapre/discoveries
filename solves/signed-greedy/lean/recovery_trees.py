"""Generate short, explicitly checkable refutations from the first 18 terms.
All coefficients remain variables. The Lean kernel checks every branch.
"""
from math import gcd
from functools import reduce
from collections import Counter
from pathlib import Path
START=[1,2,3,4,5,7,8,9,11,15,16,18,19,20,22,25,26,28,31,32,34,37,38,40,43,44,46,49,50,52,55,56,58,61,63,64,65]

def norm(row):
    g=reduce(gcd,row)
    if not g:return row
    if next(v for v in row if v)<0:g=-g
    if g==1:return row
    return tuple(x//g for x in row)

def raw(v,B):
    for i,e in B:
        v=tuple(x*e[i]-y*v[i] for x,y in zip(v,e))
    return v

def eliminate(v,B):return norm(raw(v,B))

def row(h,i,x,v):
    return tuple(START[i+j]-x if j<h else 0 for j in range(5))+(x-v,)

def make(h,N,answer=None):
    avoid=[(i,j,row(h,i,START[i+h],v))
           for i in range(N-h) for j,v in enumerate(START[:N])]
    trials={}
    for n in range(h,N):
        for x in range(START[n-1]+1,START[n]):
            tests=[row(h,i,START[i+h],x) for i in range(n-h)]
            tests+=[row(h,n-h,x,v) for v in [x]+START[:n]]
            trials[(n,x)]=tests
    freq=Counter()
    def prove(B,holes):
        # All possible reasons for the rejection of this trial must fail.
        solved=answer is not None and all(not any(eliminate(tuple(int(i==j) for i in range(5))+(-v,),B)) for j,v in enumerate(answer))
        if solved:return 'done'
        if len(B)==5:
            # At a point some skipped trial must have no possible cause.
            for k in holes:
                if all(any(eliminate(e,B)) for e in trials[k]):
                    return f"node {k[0]} {k[1]} ["+", ".join(['clash']*len(trials[k]))+"]"
            raise ValueError('other point: '+str(B))
        targets={}
        for i,j,e in avoid:
            q=eliminate(e,B)
            assert any(q)
            if q not in targets:targets[q]=(i,j)
        def score(key):
            opt=[];children=set()
            for e in trials[key]:
                q=eliminate(e,B)
                if not any(q):return None
                if not any(q[:-1]):opt.append('clash')
                elif answer is not None and q[-1]%reduce(gcd,q[:-1]):
                    opt.append('divisor '+str(reduce(gcd,raw(e,B)[:-1])))
                elif q in targets:
                    i,j=targets[q]
                    opt.append(f'hit {i} {j}')
                else:
                    children.add(q);opt.append(raw(e,B))
            return (sum(type(z)==tuple for z in opt),len(children),len(opt),key,opt)
        candidate=[s for s in map(score,holes) if s]
        if not candidate:raise ValueError(str(B))
        _,_,_,(n,x),opt=min(candidate)
        freq[x]+=1
        children=[]
        for o in opt:
            if type(o)==str:
                children.append(o)
            else:
                p=next(i for i,v in enumerate(o) if v)
                children.append(prove(B+[(p,o)],[k for k in holes if k!=(n,x)]))
        return f'node {n} {x} ['+',\n'.join(children)+']'
    s=prove([],list(trials))
    print(h,N,len(s),sum(freq.values()),s.count('done'),s.count('hit '),s.count('clash'),s.count('divisor'))
    return s

def display(code):
    return code.replace(',\n',', ').replace(', node',',\n  node').replace('], hit','],\n  hit')

def parameters(answer):
    def needed(j,z):
        return '⟨'+','.join(map(str,[int(j==i) for i in range(5)]+[-z]))+'⟩'
    return ',\n  '.join(needed(j,z) for j,z in enumerate(answer))

def emit():
    root=Path(__file__).parent
    for h in range(1,5):
        tree=display(make(h,18))
        assert ('  '+tree+'\n') in (root/'FirstEighteen.lean').read_text()
    code=["""import MinimumPrefix

/-!
Generated case splits for inverse identification. All leaves are checked
by the verifier in Disjunction. The inputs are the observed terms alone.
-/
namespace SignedGreedy.Recovery
open SignedGreedy.Recovery.Tree

set_option maxRecDepth 60000
set_option maxHeartbeats 60000000

def data : ℕ → ℤ"""]
    code += [f'  | {i} => {x}' for i,x in enumerate(START)] + ['  | _ => 0\n']
    for h,N,ans in [(4,16,[1,-8,18,-17]),(5,37,[-15,13,2,16,-12])]:
        f='sample' if h==4 else 'data'
        code.append(f"""def target{h} : List Form := [
  {parameters(ans)}]

private def proof{h} : Tree :=
  {display(make(h,N,ans))}

theorem certificate{h} : verify {h} {N} {f} target{h} 7 [] proof{h} = true := by
  decide +kernel

theorem identifies{h} {{w : Weights}} (fit : Fits {h} {N} {f} w) :
    ∀ y ∈ target{h}, y.val w = 0 :=
  sound fit certificate{h} (by simp)
""")
    code.append("end SignedGreedy.Recovery\n")
    (root/'Recognition.lean').write_text('\n'.join(code))

if __name__=='__main__':emit()
