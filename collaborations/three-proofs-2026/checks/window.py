"""Exercise the three regimes of Theorem 10 of the Quet manuscript.

The sample table uses actual values of a(n) and both evaluations of
the integrals. The second table only tests the power tail for very
large exponents. It does not estimate the oscillatory error there.
"""
from decimal import Decimal as D, localcontext, ROUND_CEILING
from cutoff import budget, coefficients
from jumps import value
from quet_waves import correction, errors


def rows(e, prec, n, actual, history):
    with localcontext() as ctx:
        ctx.prec=prec
        m,omega=correction(n,history)
        r=errors(n,actual)
        j=budget(n)
        assert j>=2 and ((j-1)**2 << (j-1)) < e <= (j*j << j)
        return (j, m, *(r[h]-omega for h in (j,j-1,j-2)))


def actual_regimes():
    print("Full residual B, including the two integral terms in the correction")
    print("log2(n) | J(n) | m | B_J | B_(J-1) | B_(J-2)")
    for e in [16,17,40,72,73,144,256,257,448,449]:
        n=1<<e
        actual,history=value(n,trace=True)
        r=rows(e,256,n,actual,history)
        s=rows(e,300,n,actual,history)
        # Compare before formatting and without losing the small residual.
        assert r[:2]==s[:2] and all(abs(x-y)<D('1e-80') for x,y in zip(r[2:],s[2:]))
        print(e,*r[:2],*(format(x,'.10g') for x in r[2:]))


def series_only():
    with localcontext() as ctx:
        ctx.prec=140
        two=D(2)
        c=two/3
        for i in range(2,500):
            c/=1+two**(-i)
        coef=coefficients()
        coeffs=[next(coef) for _ in range(160)]
        print("Power tail only, with the parity sign left in the value")
        print("target | h | log2(n) | (H - H_h)/n")
        for target in map(D,['-3','-0.25','0','0.25','3']):
            for b in [8,16,32,64]:
                h=b+int(target<0)
                shift=(abs(target)/c).ln()/two.ln() if target else D(-h)
                f=(shift+D(h*(h+3))/2)*(1<<(h+1))
                s=int(f.to_integral_value(rounding=ROUND_CEILING))
                assert s-1 < f <= s
                assert h*h << h < s <= (h+1)**2 << (h+1)
                j=D(s)/D(1<<(h+1))
                assert shift <= j-D(h*(h+3))/2 < shift+1/D(1<<(h+1))
                total=D(0)
                for k in range(h,len(coeffs)):
                    total+=coeffs[k]*two**j
                    j/=2
                assert abs(total-target) <= D(5)*(two**(-h))
                print(target,h,s,format(total,'.20f'))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    actual_regimes()
    series_only()
    print("PASS")
