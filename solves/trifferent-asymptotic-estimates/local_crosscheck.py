"""Local verification with no arithmetic approximations for the sparse ternary block inequality."""
from itertools import product, combinations
from fractions import Fraction as Q
from functools import lru_cache

def good(x,y,flip=False):
    return x==0 or y==0 or (x%3==y%3) or ((x>3)==(y>3)) != flip

# States 1,2,3 and 4,5,6 give the two orientations of three lines.
# After switching signs make all radial edges equal to the first sign.
states=tuple(range(7))

@lru_cache(None)
def lists(n):
    return sorted({tuple(x for x in states if all(good(x,a) for a in env))
                  for env in product(states, repeat=n)})

def check(d):
    pairs=list(combinations(range(d),2))
    arms={u: sum(all(good(x,y) for y in u) for x in states) for u in product(states,repeat=d)}
    count=0
    best=Q(7)
    for label in product((0,1,2),repeat=len(pairs)):
        edges=[(a,b,t==2) for (a,b),t in zip(pairs,label) if t]
        admissible=[lists(d-1-sum(i in e[:2] for e in edges)) for i in range(d)]
        configs=[u for u in arms if all(good(u[a],u[b],flip) for a,b,flip in edges)]
        for choices in product(*admissible):
            total=number=0
            for u in configs:
                if all(x in L for x,L in zip(u,choices)):
                    total+=arms[u]
                    number+=1
            count+=1
            factor=Q(total,number)
            if factor<best: best=factor
    print(f'{d} single neighbors, {count} boundary patterns, minimum {best}')
    assert (count,best)=={2:(51,Q(199,49)),3:(11720,Q(22,7))}[d]
    assert best**2>81*Q(5,9)**(d+1)
if __name__=="__main__":
    check(2)
    check(3)
