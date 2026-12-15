"""Independently eliminate the moving coefficient using Taylor jets and SymPy."""
from itertools import combinations
from math import comb, factorial, gcd, lcm
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from sympy import Matrix, Poly, QQ, ZZ
from sympy.polys.euclidtools import dup_resultant
from sympy.polys.rings import ring

R, moving, ratio = ring('moving,ratio', QQ)


def nodes(a, b):
    return [3*a, 2*a+b, a+2*b, 3*b]


def choose(t, k):
    result = R.one
    for j in range(k):
        result *= t-j
    return result / factorial(k)


def integer_form(q):
    multiple = lcm(*(int(v.denominator) for v in q.values()))
    degree = q.degree()
    rows = [[0]*(q.degree(1)+1) for _ in range(degree+1)]
    for (a,b), c in q.items():
        rows[degree-a][b] = int(multiple*c)
    return rows


def evaluate(rows, t):
    return [sum(v*t**i for i,v in enumerate(row)) for row in rows]


def sampled_resultant(f, g):
    # The Sylvester determinant has deg_z(g) rows from f and deg_z(f) from g.
    bound = f.degree()*g.degree(1) + g.degree()*f.degree(1)
    frows, grows = integer_form(f), integer_form(g)
    first = 20
    while True:
        fvals = [evaluate(frows,i) for i in range(first,first+bound+2)]
        gvals = [evaluate(grows,i) for i in range(first,first+bound+2)]
        if all(v[0] for v in fvals+gvals):
            break
        first += bound+2
    values = [int(dup_resultant(u,v,ZZ)) for u,v in zip(fvals,gvals)]
    coeff = []
    for k in range(bound+1):
        q,r = divmod(values[0],factorial(k))
        assert r==0
        coeff.append(q)
        values = [b-a for a,b in zip(values,values[1:])]
    assert values==[0]  # one more evaluation checks interpolation
    result = [0]
    for k in range(bound,-1,-1):
        # Newton form based at consecutive integer arguments.
        shift=first+k
        result = [coeff[k]-shift*result[0]] + [
            result[i-1]-shift*result[i] for i in range(1,len(result))] + [result[-1]]
        while len(result)>1 and result[-1]==0:
            result.pop()
    return Poly.from_list(list(reversed(result)),ratio.as_expr(),domain=ZZ).primitive()[1]


def candidate_ratios(anchor, pair, other):
    fixed = [nodes(*pair), nodes(*other)]
    powers = sorted(set(fixed[0] + fixed[1]))
    m = len(powers)
    # Solve the first m Taylor equations at 1, combining colliding powers.
    inv = Matrix([[comb(s,k) for s in powers] for k in range(m)]).inv()
    rhs = [-sum(comb(3,j)*moving**j*choose(t,k)
                for j,t in enumerate(nodes(anchor,ratio))) for k in range(8)]
    coeff = {t: sum(R(QQ.convert(inv[i,k]))*rhs[k] for k in range(m))
             for i,t in enumerate(powers)}
    constraints = [sum(comb(s,k)*h for s,h in coeff.items())-rhs[k] for k in range(m,8)]
    for arm, second in (fixed, fixed[::-1]):
        h = [coeff[s] for s in arm]
        identities = [
            ((0,1,2), h[1]**2-3*h[0]*h[2]),
            ((1,2,3), h[2]**2-3*h[1]*h[3]),
            ((0,1,2,3), h[1]*h[2]-9*h[0]*h[3]),
            ((0,1,3), h[1]**3-27*h[0]**2*h[3]),
            ((0,2,3), h[2]**3-27*h[0]*h[3]**2)]
        constraints.extend(q for indices,q in identities if all(arm[i] not in second for i in indices))
    # The six endpoints are genuine, so the moving coefficient is nonzero.
    forms = [q.exquo(moving**min(k[0] for k in q)) for q in constraints if q]
    forms.sort(key=lambda q: q.degree())
    divisor = None
    for other_form in forms[1:]:
        resultant = sampled_resultant(forms[0],other_form)
        if resultant:
            divisor = resultant if divisor is None else divisor.gcd(resultant)
    if not divisor:
        raise AssertionError('No condition on the sixth endpoint')
    roots = divisor.ground_roots()
    return sorted(Fraction(int(x.p),int(x.q)) for x in roots)


def normalized_span(t, end):
    d = t.denominator
    exps = [0, end*d, t.numerator]
    return max(exps)-min(exps)  # gcd(five fixed integer offsets)=1, gcd(d,numerator)=1


def check_template(points):
    count = worst = 0
    for anchor in points:
        remaining = sorted(set(points)-{anchor})
        for mate in remaining[1:]:
            pair = (remaining[0],mate)
            other = sorted(set(remaining)-set(pair))
            roots = candidate_ratios(anchor,pair,other)
            if roots:
                worst = max(worst, max(normalized_span(t,points[-1]) for t in roots))
            count += 1
    return points,count,worst


if __name__ == '__main__':
    # Generate from ALL five-subsets of a nine-term progression, including all
    # translates and dilations, then canonicalize. The GP program fixes both ends.
    templates = set()
    for subset in combinations(range(9),5):
        pts = tuple(v-subset[0] for v in subset)
        pts = tuple(v//gcd(*pts) for v in pts)
        reflected = tuple(pts[-1]-v for v in pts[::-1])
        templates.add(min(pts,reflected))
    count = worst = 0
    with ProcessPoolExecutor(max_workers=4) as pool:
        for pts,size,span in pool.map(check_template,sorted(templates)):
            print(f'{pts}  {size} matchings  candidate span <= {span}',flush=True)
            count += size
            worst = max(worst,span)
    assert (len(templates),count,worst)==(37,555,24)
    print('PASS independent Taylor elimination, 37 templates, 555 matchings, maximum candidate span 24')
