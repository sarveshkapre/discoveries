"""Mutation tests for the numerical certificates and incremental cone."""
from copy import deepcopy
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Assertions must be enabled.")
root=Path(__file__).resolve().parent
W=run_path(str(root/'witnesses.py'))
C=run_path(str(root/'cone.py'))
assert len(set(e['graph6'] for e in W['registry']))==18

def rejects(func,error):
    try:
        func()
    except error:
        return
    raise AssertionError("Accepted a damaged witness")

def modify(path,value):
    obj=deepcopy(W['registry'][0])
    p=obj
    for i in path[:-1]:
        p=p[i]
    p[path[-1]]=value
    rejects(lambda:W['check_cert'](obj),AssertionError)

key='fractional_clique_transversal_certificate'
changes=[
    (['graph6'],'D??'),
    (['n'],6),
    (['maximal_cliques',0],[0]),
    (['minimum_clique_transversals'],[]),
    (['tau'],2),
    (['integrality_gap_numerator'],0),
    ([key,'value_denominator'],3),
    ([key,'primal_vertex_weights',0],'1/3'),
    ([key,'dual_clique_weights',0],'2/3')]
for path,v in changes:
    modify(path,v)

cycle=[3,6,12,24,17]
dual=C['blocker'](cycle)
X=C['extremes'](5,cycle)
Y=C['extremes'](5,dual)
assert set(C['blocker'](dual))==set(cycle)
assert set(X)=={(2,1,1,1,1,1)}|{(1,)+tuple(a>>i&1 for i in range(5)) for a in dual}
assert set(Y)=={(3,1,1,1,1,1)}|{(1,)+tuple(a>>i&1 for i in range(5)) for a in cycle}
for u,v,reverse in ((X,Y,False),(Y,X,True)):
    assert C['check'](5,u,v,reverse)==1
    rejects(lambda:C['check'](5,u,[(1,0,0,0,0,0)],reverse),ArithmeticError)
# The finite checks have a hard upper order of nine.
rejects(lambda:C['main'](10),ArithmeticError)
# All pairs on six points give a fractional vector of halves. The first
# chord must fail against the opposite vector with all entries 1/5.
pairs=[(1<<i)|(1<<j) for i in range(6) for j in range(i)]
opp=C['blocker'](pairs)
rejects(lambda:C['check'](6,C['extremes'](6,pairs),C['extremes'](6,opp),False),ArithmeticError)
print('Cycle vertices agree. Rejected nine damaged graph certificates, two invalid vectors, an unsupported order and an invalid chord for a different hypergraph.')
