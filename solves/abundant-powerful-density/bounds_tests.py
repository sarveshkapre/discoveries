"""Fast certificate checks on arithmetic, enclosure direction and input provenance."""
import unittest
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import certificate as c
import incoming as i
import json

HERE = Path(__file__).resolve().parent

def in_order(outer, inner):
    a,b,q = outer
    x,y,r = inner
    return q > 0 and r > 0 and a*r < x*q <= y*q < b*r

class TestCertificate(unittest.TestCase):
    def test_shift_intervals(self):
        for L in (900000, 9000000, 90000000):
            c.LOG_SCALE = L
            lo, hi = c.log_interval(2, 1)
            self.assertEqual(i.bounds(2, 1, L),
                             (lo*L//c.LOG_PRECISION, -(-hi*L//c.LOG_PRECISION)))
            for p in [2,3,5,7,11,13,9973]:
                left, right = c.prime_weights(p)
                a, b = {}, {}
                for w, x, y in i.weights(p,L):
                    a[x] = a.get(x,0)+w
                    b[y] = b.get(y,0)+w
                self.assertEqual(left.keys(),a.keys())
                self.assertEqual(right.keys(),b.keys())
                self.assertTrue(all(m<=a[x] for x,m in left.items()))
                self.assertTrue(all(m<=b[x] for x,m in right.items()))
                self.assertLessEqual(sum(a.values()), 2**60)
                self.assertEqual(sum(a.values()), sum(b.values()))
        with self.assertRaises(ArithmeticError):
            i.bounds(4,1,900000)

    def test_active(self):
        for p in [10007,10009,99991,1000003,89999999,90000000]:
            scale = 2**24
            r = isqrt(p*scale**2)
            a = F((p-1)*r,p*r+scale)
            b = F(r+1+scale,p*(r+1)+scale)
            s = isqrt(p*2**224)
            z = F(s,2**112)
            self.assertLessEqual(a,(p-1)*z/(p*z+1))
            z += F(1,2**112)
            self.assertLessEqual(b,(z+1)/(p*z+1))
            self.assertLessEqual(a+b,1)
            self.assertLess(p*(r+1)*2**60,2**128)

    def test_tail(self):
        self.assertLess(3**30, 2**48)
        for L in [300000,900000,9000000,90000000]:
            t = (1+F(1,isqrt(L)))*8*(F(1,L)+F(1,30))
            self.assertLess(t, F(1,3))
        self.assertEqual(sum(1 for k in range(30) if k%2 and k%3 and k%5),8)

    def test_comparison(self):
        info = json.loads((HERE/'comparison.json').read_text())
        p = info['public_pr_161300_numerators_and_denominator']
        old = info['local_numerators_and_denominator']
        self.assertTrue(in_order(p,old))
        for scale, row in info['enclosures'].items():
            a,b = row['forward'], row['incoming']
            self.assertTrue(in_order(old,a))
            self.assertTrue(in_order(a,b))
            self.assertFalse(in_order(b,a))
            self.assertFalse(in_order(a,[b[1],b[0],b[2]]))
            self.assertFalse(in_order(a,[b[0],a[1]+1,a[2]]))
            old = a
        self.assertEqual(int(scale),90000000)
        self.assertTrue(in_order([50727257,50728145,10**8],old))
        self.assertLess((old[1]-old[0])*p[2]*99,(p[1]-p[0])*old[2])

if __name__=="__main__":
    unittest.main()
