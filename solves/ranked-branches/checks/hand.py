"""Arithmetic for the short .92 and .994 bounds, checked two ways on the lower side."""
from fractions import Fraction as Q
from math import comb, prod


def coefficients(s, z, q):
    """Coefficients in x^j (1-x)^(7-j) from the ordinary power expansion.
    Clear (1+x)^5. Terms are x^i (1+x)^k with i+k at most seven.
    """
    p = [Q(0)]*8

    def add(coeff,i,k):
        for j in range(k+1):
            p[i+j] += coeff*comb(k,j)

    add(1,0,5)
    cubic = [Q(1), -s, -s*(1-s)/2, -s*(1-s)*(2-s)/6]
    for i,x in enumerate(q):
        add(-x*(s+i),i,5)
        for j,c in enumerate(cubic):
            add(-x*(1-z)*c,i+j,5-i-j)
    return [sum(p[i]*comb(7-i,j-i) for i in range(j+1)) for j in range(8)]


def main():
    s,z = Q(23,50),Q(5,8)
    q = [Q(200,167),Q(1,10),-Q(1,64)]
    b = coefficients(s,z,q)
    assert min(b)>=0
    assert [x*106880000000 for x in b] == [
        0,2467520000,21610450000,72532246600,112712443398,
        75006513797,13694073800,2118886801]
    # Changing the constant by +1/1000 destroys the majorization at zero.
    assert min(coefficients(s,z,[q[0]+Q(1,1000),*q[1:]]))<0
    assert sum(q)>2*z**20
    gain=(1-z*z)*(sum(q)-2*z**20)**2
    assert gain>Q('1.0012')
    print(f'Hand bound with 20 ranks > {gain*10**8//1}/10^8')
    assert 2**7 * Q(5,8)**10 > 1
    bound=Q(40,7)*(prod(Q(2*j,2*j+1) for j in range(1,24))-Q(1,128))
    assert bound<Q('.995')
    print('Arithmetic charge at .994 gives at most',bound)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    main()
