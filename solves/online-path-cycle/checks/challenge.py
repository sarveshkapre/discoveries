"""Faults in the reconstructed rules at every orientation of the exceptional cases."""
from independent import *
def scalar_rank(rows):
    # Actual field projections, dense elimination by column in reverse order.
    X=list(map(coeff,rows))
    piv=0
    for c in reversed(range(53)):
        if c==3:pad=piv
        k=next((i for i in range(piv,len(X)) if X[i][c]),None)
        if k is None:continue
        X[piv],X[k]=X[k],X[piv]
        for i in range(piv+1,len(X)):
            if X[i][c]:
                f=X[i][c]*pow(X[piv][c],-1,67)%67
                X[i]=[(u-f*v)%67 for u,v in zip(X[i],X[piv])]
        piv+=1
    return piv-pad

def run():
    c=Counter()
    for p in paths():
        X=deal(p)
        N={i:{p[(j-1)%7],p[(j+1)%7]} for j,i in enumerate(p)}
        if not all(len(N[i]&set(range(4)))==1 for i in range(4)):continue
        if len(N[4]&set(range(4)))==1:
            d,=N[4]&set(range(4))
            g,=N[4]&{5,6}
            # Drop w from w + U₂. D,F,G can now compare U₂ with V₂.
            good=sum((X[v] for v in (d,5,6)),())
            bad=list(good)
            j=7*(g-4)+1
            bad[j]=bad[j][1:]
            assert scalar_rank(good)==0 and scalar_rank(bad)==1
            c['extension, privacy lost']+=1
        else:
            # Repeating a closing coordinate deletes an independent evaluation.
            good=X[5]+X[6]
            bad=list(good);bad[7]=bad[8]
            assert scalar_rank(good)==4 and scalar_rank(bad)==3
            c['bridge, closure lost']+=1
    assert c=={'extension, privacy lost':96,'bridge, closure lost':48}
    print('Detected all deliberate faults',dict(c))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not optimize')
    run()
