"""Independent enumeration and finite checks for the multiplicity local law.
Run with Python 3.10 or later. No dependencies, files or network required.
"""
from collections import Counter
from math import exp, sqrt, pi
LIMIT = 50
# Seven comparison values from Vladeta Jovovic, OEIS A403226 (CC BY-SA 4.0)
# https://oeis.org/A403226/b403226.txt (consulted 26 December 2026)
source = {10:28, 20:443, 30:3745, 40:24035, 50:126416,
          100:104233339, 500:912287776583696558310}
def partitions(s, cap):
    if not s:
        yield ()
    for i in range(min(s, cap), 0, -1):
        for tail in partitions(s-i, i):
            yield (i,)+tail

def retained(partition):
    return sum(set(Counter(partition).values()))

def main():
    ordinary, shifted = Counter(), Counter()
    diag, rep = Counter(), Counter()
    def walk(j, S, T, vals):
        # Independent encoding by multiplicity of each positive size.
        L = sum(vals)
        A = S + T - L
        if A > LIMIT:
            return
        for y in range(LIMIT-(S+T)+1):
            shifted[S+T+y, L+(0 if y in vals else y)] += 1
        y = A-L
        if y > 0 and y not in vals:
            diag[A] += 1
        # If A+y=L, then y=L-A<=0. Hence the duplicate
        # branch on this particular diagonal can only have y=0.
        if L == A:
            rep[A] += 1
        for i in range(j, LIMIT-S+1):
            for r in range(1, (LIMIT-S)//i+1):
                walk(i+1,S+i*r,T+r,vals|{r})
    walk(1,0,0,set())
    for s in range(LIMIT+1):
        for lam in partitions(s,s):
            ordinary[s,retained(lam)] += 1
    assert ordinary == shifted
    for n in range(LIMIT//2+1):
        assert diag[n]+rep[n] == ordinary[2*n,n]
    assert all(rep[n] == 1 for n in range(LIMIT+1))
    print(sum(ordinary.values()), "partitions in both enumerations")
    print(len(ordinary), "occupied cells through size", LIMIT)
    print("Each diagonal count has exactly one contribution with no ones.")
    c = sqrt(pi)*exp(1.5*(1-0.57721566490153286))/(4*2**.25*3**.75)
    for n,a in source.items():
        if n<=LIMIT:
            assert a == diag[n]+rep[n]
        approx = c*exp(pi*sqrt(2*n/3))*n**(-1.25)
        print(n, a, "exact / equivalent", f"{a/approx:.7f}")
if __name__ == "__main__":
    main()
