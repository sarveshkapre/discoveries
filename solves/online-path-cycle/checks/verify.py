"""Independent of the LP. Check every arrival order and every coalition."""
from itertools import permutations, combinations
from c7 import next_share
def rank(rows):
    piv={}
    for row in rows:
        v={j:a%67 for j,a in enumerate(row) if a%67}
        while v:
            j=min(v)
            if j not in piv:
                inv=pow(v[j],-1,67)
                piv[j]={q:a*inv%67 for q,a in v.items()}
                break
            f=v[j]
            for q,a in piv[j].items():
                w=(v.get(q,0)-a*f)%67
                if w:v[q]=w
                elif q in v:del v[q]
    return len(piv)
def run():
    seen={};n=0;cl=0;qs=0
    for order in permutations(range(7)):
        X=();h=()
        for i,a in enumerate(order):
            h=h+(sum(2**j for j,b in enumerate(order[:i]) if abs(a-b) in (1,6)),)
            R=next_share(h,X)
            assert len(R)==7 and all(len(r)==53 for r in R)
            assert R==seen.setdefault(h,R)
            X+=R,
        for mask in range(128):
            selected=[i for i in range(7) if mask>>i&1]
            Y=[row for i in selected for row in X[i]]
            qual=any(abs(order[i]-order[j]) in (1,6) for i,j in combinations(selected,2))
            delta=rank(Y)-rank(r[4:] for r in Y)
            assert delta==4*qual, (order,h,selected,qual,delta)
            cl+=1;qs+=qual
        n+=1
    print('orders',n,'prefixes',len(seen),'counts',[sum(len(h)==k for h in seen) for k in range(1,8)])
    print('coalitions',cl,'qualified',qs,'independent',cl-qs)
    assert n==5040 and cl==645120 and len(seen)==913
    print('PASS')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    run()
