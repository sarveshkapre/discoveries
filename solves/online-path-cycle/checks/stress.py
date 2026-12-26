"""Negative controls. Every fault below must be caught by both exact tests."""
from itertools import permutations
from witnesses import construct,private,recover
from verify import rank


def find(prefix):
    seen={():()}
    for tail in permutations(range(1,7)):
        graph,h,X=construct((0,)+tail,seen)
        if h[:len(prefix)]==prefix:return X
    raise AssertionError(prefix)


def reject(X,view,qualified,msg):
    rows=[r for i in view for r in X[i]]
    delta=rank(rows)-rank(r[4:] for r in rows)
    assert delta!=4*qualified
    try:(recover if qualified else private)(X,view)
    except ValueError:print(msg,'rank difference',delta,'identity rejected')
    else:raise AssertionError('identity survived '+msg)


def replace(X,i,j,row):
    R=list(X)
    R[i]=R[i][:j]+(row,)+R[i][j+1:]
    return R


def run():
    # A B C D E F G arrive in this order. E extends D. F joins A,C. G joins B,E.
    X=find((0,1,0,4,8,5,18))
    # Find the second pad on AB in the order used by both endpoints.
    def index(row):
        j,=[j for j in range(4,53) if row[j]]
        return j
    A={index(r):r for r in X[0]}
    B={index(r):r for r in X[1]}
    U2=A[sorted(A.keys()&B.keys())[1]]
    reject(replace(X,6,1,U2),(3,5,6),False,'remove the extra mask on U2')
    reject(replace(X,6,1,X[6][2]),(1,6),True,'duplicate a decoding row')
    reject(replace(X,4,1,tuple(-x%67 if i<4 else x for i,x in enumerate(X[4][1]))),
           (1,2,4),False,'reverse a secret coefficient')
    # E joins A,D, F extends B. Remove the common closing value.
    Y=find((0,1,0,4,9,2,36))
    reject(replace(Y,6,0,Y[6][1]),(5,6),True,'remove closure')
    reject(replace(Y,5,4,Y[6][0]),(2,5),False,'issue the shifted value one step early')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    run()
