"""Check the algebra in the manuscripts by tensor-grid interpolation.

Every comparison below is a polynomial identity over the rationals.
The degree in each variable is at most two, except the two cubic
calculations which use four nodes on each axis. Such an identity
holds everywhere if it holds on the indicated grid. This test helps
catch transcription mistakes and does not verify absolute bounds.
"""
from fractions import Fraction as Q
from itertools import product


def nodes(count,degree=2):
    return product(map(Q,range(-1,degree)),repeat=count)


def votes():
    for m,v,e in nodes(3):
        assert ((m+4*v-1+3*e)**2 - 4*(m*(4*v-1)+e)
                ==(m-4*v+1)**2+(6*(m+4*v-1)-4)*e+9*e**2)
        assert (2*m+4*v-5)**2-8*m*(2*v-1)==(2*m-3)**2+8*(2*v-1)*(v-2)
    for u,v,e,g in nodes(4):
        n=4*u*v-u-2*v+e-g
        x=u+2*v-1
        t=u-2*v
        L=4*(u*v+e)-n-1
        assert 2*n+1+t*t==x*x+2*(e-g)
        assert L**2-(2*n+1)==t*t+(6*x-2)*e+(2*x+2)*g+(3*e+g)**2
        assert x*x-t*t==(2*u-1)*(4*v-1)==2*(4*u*v-u-2*v)+1
    print("Election envelope, product and even-count identities passed.")


def squares():
    for n,a,c in nodes(3):
        w=n-a
        k=Q(7,10)*w
        F=lambda k:100*(a*a+c*w+2*c*c+k*(n-2*c))-56*n*n
        assert F(k)==(20*a+4*c-7*n)**2/4+(196*c-13*n)**2/196+Q(87,98)*n*n
        k=Q(9,10)*(w-c)
        assert F(k)==(20*a+8*c-9*n)**2/4+(364*c-67*n)**2/364+Q(129,91)*n*n
    for n,a,b,c in nodes(4):
        S=n-a-b
        G=a*a+2*b*b+S*S+Q(2,3)*c*c+Q(2,3)*c*(n-b-S)+Q(16,25)*n*(S-c)
        assert (75*G-42*n*n==(150*a+75*b+25*c-99*n)**2/150+
                (375*b-25*c-99*n)**2/750+Q(9,125)*(25*c-6*n)**2)
        F=(a*a+b*b+(b*b-1+(2*b-1)*S)/3+(c-Q(1,2))*(n-b)+Q(3,4)*(n-c)*(S-c)-n*n/2)
        assert (9360*F==5*(39*a-13*b-12*n+8)**2+13*(20*b-6*n+17)**2+
                195*(6*c-2*n-b+3*a)**2+372*n*n-4188*n-7197)
    for n,a,x,b,c,m,d in nodes(7):
        y=n-b-c
        e=n-m-d
        D=a*a+x*x+b*b+y*y+c*c-5
        threshold=3*m*m+d*d+e*e-5
        assert (2*(D-threshold)==2*(a*a-b*b)+2*(x*x-b*b)+
                (b-m)*(7*(b+m)-2*n)+(y-c)**2-(d-e)**2)
    print("Four shelf completions of squares and the second-threshold identity passed.")


def recurrence():
    for p,u,j in nodes(3,3):
        fp=(p*p-u*u+2*j)/2
        # The lag sum and the sum over F cancel from the two sides.
        lhs=(-1+(p**3-p)/3-p*fp+j*j)/2-u**3/6
        rhs=(-1-p/3-p*j+j*j)/2-(p-u)**2*(p+2*u)/12
        assert lhs==rhs
    for t,a,b in nodes(3,3):
        assert (t+1)*a*b+(t+1)*t*a*a/2-(t*a*b+t*(t-1)*a*a/2)==a*(b+t*a)
    for j in range(128):
        q=Q(1,2**(j+2))
        assert 2*(Q(1,2+2*q)-Q(1,2))==-q/(1+q)
    print("Quet transfer, second jump, and coefficient ratios through index 127 passed.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    votes()
    squares()
    recurrence()
    print("PASS")
