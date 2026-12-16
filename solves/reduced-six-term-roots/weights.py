"""Compare the real-variable proof with the exact polynomials in the certificate."""
from fractions import Fraction
from math import prod
from pathlib import Path
import runpy

certificate = runpy.run_path(str(Path(__file__).with_name('boxes.py')))
Poly = certificate['Poly']
T, S, U = (certificate[name] for name in ('T','Z','U'))
Xn, Xd, Yn, Yd, Cn, Cd = (certificate[name] for name in ('Xn','Xd','Yn','Yd','Cn','Cd'))
# Scale original offsets by T*U*(1-S), where S=Z and U=12V.
den = T*U*(1-S)
start = S*U
wide = 2*U*(1-S)
last = 2*(11+T)*(1-S)


def scaled_weight(e):
    return (start+e)*prod(wide+last+i*den-e for i in range(3))


lo = [scaled_weight(i*den) for i in range(3)]
hi = [scaled_weight(wide+i*den) for i in range(3)]
assert Xn*lo[1]*hi[2] == Xd*lo[2]*hi[1]
assert Yn*lo[1]*hi[0] == Yd*lo[0]*hi[1]
assert Cn*(wide*wide-den*den) == Cd*(wide*wide-4*den*den)
# The signs for alternatives S and E, with a=2/T and all multipliers positive.
assert certificate['blocked'] == (2+T)*(2+2*T)*Xd-(2-T)*(2-2*T)*Xn
assert certificate['end'] == Cn*((4-2*T)*Xd-(2-2*T)*Xn)*Yd-2*Cd*Yn*Xd
# lambda=2+(g/d)(a-2). Check both polynomials at each choice.
for g,d in [(9,10),(17,20),(19,20)]:
    lam = 2*d*T+g*(2-2*T)
    low, high = lam-d*T, 2*d+d*T-lam
    left0, left2 = lam, lam-2*d*T
    right0, right2 = 2*d-lam, 2*d+2*d*T-lam
    P = left0*high*Yn-right0*low*Yd
    Q = right2*low*Xd-left2*high*Xn
    N = left0*right2*Yn*Xd-left2*right0*Xn*Yd
    registered_p, registered_q, registered_good = certificate['interior'](g,d)
    assert (P,Q) == (registered_p,registered_q)
    assert 4*Cn*P*Q*Xd*Yd-Cd*N*N == registered_good
# Independently reconstruct the six products of exponent distances.
a = T   # a fresh univariate indeterminate, ordered above two
exponents = [Poly(0),Poly(1),Poly(2),a,a+1,a+2]
D = [prod((x-y if i>j else y-x) for j,y in enumerate(exponents) if j!=i)
     for i,x in enumerate(exponents)]
assert D[1] == D[4] == (a-1)*a*(a+1)
assert D[2] == D[3] == 2*(a-2)*(a-1)*a
assert D[3]*D[5]*(a*a-1) == 4*(a*a-4)*D[4]*D[4]
assert D[2]*D[3]*(a+1)*(a+1) == 4*(a-2)*(a-2)*D[1]*D[4]
print('Exact polynomial identities for W, both slope inequalities, and all five sign alternatives passed.')

s = Fraction(1,2)
def weight(e):
    return (s+e)*prod(9+i-e for i in range(3))
p,q,r,t = [weight(i)/weight(j) for i,j in ((0,1),(2,1),(4,5),(6,5))]
points = [Fraction(1,1000), Fraction(1,2), Fraction(2), Fraction(1000)]
values = [p-100*x+q*x*x-x**4*(r-100*x+t*x*x) for x in points]
assert [v>0 for v in values]==[True,False,True,False] and all(values)
for x,v in zip(points,values):
    print(f'F({x}) = {v}')
print('Three disjoint positive root intervals for a=4, b=5, s=1/2, H=1, k=100.')
