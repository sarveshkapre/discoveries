"""Small direct tests of the six-term convolution and every boundary sum."""
from functools import cache


@cache
def factors(n):
    return [(a, n//a) for a in range(1, n+1) if n % a == 0]


def check(p, N, e, odd):
    mod = p
    while N % (mod*p) == 0:
        mod *= p
    c = -4 if odd else (-2 if e == 2 else 36)

    @cache
    def inv(a):
        return pow(a, -1, mod)

    def f(a, b, u, v):
        if b % p:
            z = u*inv(b)
        elif a % p:
            z = v*inv(a)
        else:
            return 0
        if e == 4:
            F = 2*a**3*b**3-a**5*b-a*b**5
        else:
            F = a*b if not odd or (a+b) % 2 else 0
        return F*pow(z, 2*e, mod) % mod

    both = single = extended = count = 0
    for n in range(1, N):
        for a, u in factors(n):
            for b, v in factors(N-n):
                delta = (f(a,b,u,-v)-f(a,-b,u,v)+f(a,a-b,u+v,v)
                         - f(a,a+b,v-u,v)+f(b-a,b,u,u+v)-f(a+b,b,u,u-v))
                term = 0
                if (not odd or (a % 2 and b % 2)) and (a % p or b % p):
                    t = u*inv(b) if b % p else -v*inv(a)
                    term = pow(a*b, e-1, mod)*pow(t, 2*e, mod) % mod
                    if a % p and b % p:
                        assert term == (u*v)**e * inv(a)*inv(b) % mod
                        both += term
                    if b % p:
                        single += term
                assert (delta - c*term) % mod == 0
                extended += term
                count += 1
    for d, h in factors(N):
        sums = [0]*6
        for x in range(1, d):
            values = [f(0,h,x,d), f(h,0,d,x), f(h,h,d-x,-x),
                      f(x,x-d,h,h), f(x,d,0,h), f(d,x,h,0)]
            sums = [s+v for s, v in zip(sums, values)]
        assert all(s % mod == 0 for s in sums)
    assert both % mod == single % mod == extended % mod == 0
    return count


def main():
    for e, odd in [(2, False), (4, False), (2, True)]:
        cases = count = 0
        for p in ([5] if odd else [])+[7, 11, 13, 17, 19]:
            for N in sorted({p, 2*p, 3*p, 4*p, p*p, 2*p*p if p <= 11 else p,
                             p**3 if p <= 7 else p}):
                count += check(p, N, e, odd)
                cases += 1
        print("weight", e, "odd denominators" if odd else "all denominators",
              cases, "indices with prime specified,", count, "tuples checked.")


if __name__ == "__main__":
    main()
