"""Exact comparisons in the large-parameter part of the proof."""
from fractions import Fraction as F
from math import factorial, lcm


def confirm(x):
    if not x:
        raise ArithmeticError('comparison')


def upper(x):
    # Taylor through term 89, then bound the tail by a geometric sum.
    confirm(0<=x<90)
    term=total=F(1)
    for j in range(1,90):
        term*=x/j
        total+=term
    return total+term*x/90/(1-x/91)


def bounds():
    c=F(26,25)
    checks=[(c,3),(18*c,135000000),(17*c,48000000),
            (18*F(501,500),69000000),(17*F(501,500),26000000)]
    for x,u in checks:
        confirm(upper(x)<u)
    confirm(F(1475+148,2)*135000000<110000000000)
    confirm(1475*48000000<110000000000)
    confirm(F(33,100)*F(78,100)<F(51,100)**2)
    confirm(F(51,100)*69000000<36000000)
    confirm(36000000+1<36082898)
    confirm(F(242269,10**7)/16<F(1,500))
    confirm(upper(F(16))<10**8)
    print('Analytic comparisons passed.')


def radii():
    L=[1]
    for j in range(1,18*464+1):
        L.append(lcm(j,L[-1]))
    fact=[factorial(j) for j in range(465)]
    total=0
    for k in range(2,465):
        for a in range(0,(k-1)//2+2):
            ell=k-a
            r=18 if a<=1+(k-1)//10 else 17 if a<=1+(k-1)//9 else 15
            confirm(fact[k-1]*L[r*ell] < 15000000000**ell*fact[a])
            total+=1
    print('Factorial and LCM comparisons passed for',total,'pairs.')


if __name__=='__main__':
    bounds()
    radii()
