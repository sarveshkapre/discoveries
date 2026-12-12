"""Verify the finite arithmetic in the five-preimage proof by trial division.

No third-party dependencies or trust in the discovery search are needed.
The analytic lower bound uses Chen's theorem, not a numerical fit.
"""
from math import prod, isqrt
from collections import Counter


def factors(n):
    if n < 1:
        raise ValueError("positive inputs required")
    rem = n
    f = Counter()
    p = 2
    while p*p <= rem:
        while rem % p == 0:
            rem //= p
            f[p] += 1
        p += 1 if p == 2 else 2
    if rem > 1:
        f[rem] += 1
    assert prod(p**e for p,e in f.items()) == n
    return f


def sigma(n):
    return prod((p**(e+1)-1)//(p-1) for p,e in factors(n).items())


def triple(n):
    exps = list(factors(n).values())
    return prod(e+1 for e in exps), len(exps), sum(exps)


def verify():
    pairs = [(3,881), (5,587), (11,293), (13,251), (41,83)]
    b = [u*v for u,v in pairs]
    assert len(set(b)) == 5
    for (u,v),d in zip(pairs,b):
        assert factors(d) == {u:1,v:1}
        assert (u+1)*(v+1) == sigma(d) == 3528
    assert factors(3528) == {2:3,3:2,7:2}
    P = 25646167
    assert sigma(17**6) == P and factors(P) == {P:1}
    assert sigma(23**2) == 7*79 and sigma(2**2) == 7
    assert sorted(factors(79)) == [79]
    assert tuple(map(sigma,(168,5,11))) == (480,6,12)
    print("multipliers",b,"common sigma",3528)
    print("sigma(17^6)",P,"prime by trial division through",isqrt(P))
    for r,y in [(1,23),(2,2)]:
        h = 17**6*y*y
        target = {2:4,3:2,7:3,P:1}
        if r == 1:
            target[79] = 1
        for d in b:
            assert sorted(factors(d*h).values()) == [1,1,2,6]
            assert factors(2*sigma(d*h)) == target
        for p in range(887,20000,2):
            if factors(p) != {p:1}: continue
            m = (p+1)//2
            if triple(m)[1:] != (r,r) or set(factors(m)) & set(target): continue
            t = p*h
            vals = [d*t for d in b]
            images = {sigma(n) for n in vals}
            assert len(images)==1
            s = images.pop()
            assert factors(s) == Counter(target)+factors(m)
            assert sorted(factors(s).values()) == [1,1,1,2,3,4]
            for n in vals:
                assert sorted(factors(n).values()) == [1,1,1,2,6]
                assert triple(n) == (168,5,11)
                assert triple(s) == tuple(map(sigma,triple(n))) == (480,6,12)
            print("r =",r,"p =",p,"m =",m,"t =",t,"sigma =",s)
            print("preimages",vals)
            break
        else:
            raise RuntimeError("no example in range")


if __name__ == "__main__":
    if not __debug__: raise RuntimeError("Use normal Python with assertions enabled")
    verify()
