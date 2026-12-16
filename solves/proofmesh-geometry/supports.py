"""Exact support and deletion checks. Uses only the Python standard library."""
from fractions import Fraction as F


def require(test):
    if not test:
        raise ValueError("certificate mismatch")


def dot(p, q):
    require(len(p) == len(q))
    return sum(u*v for u, v in zip(p, q))


def panels(d, e):
    # Scalars are exact. The two normals both have coordinate sum 1.
    g = 4-2*e
    a = [F(2)] + [F(6)]*(d-1)
    v = [F(g*(d-1))] + [F(-2*g)]*(d-1)
    b = [x + y + 6-e for x, y in zip(a, v)]
    p = F(d, d-1)
    w = [[F(1)]+[F(-3*(i == j)) for j in range(d-2)]+[F(1)]
         for i in range(d-2)]
    w.append([-sum(row[j] for row in w) for j in range(d)])
    a_rows = [a] + [[x + p*y + z for x,y,z in zip(a,v,r)] for r in w]
    b_rows = [b] + [[x - p*(y+g) + z for x,y,z in zip(b,v,r)] for r in w]
    return a_rows, b_rows


def system(d, e, speed):
    a, b = panels(d,e)
    n = 2*d+1
    rows = [[F(i == j) for j in range(n+1)] for i in range(n)]
    rows.append([F(0)]*(n-1)+[F(-1),F(1)])
    for offset in (0,d):
        r = [F(offset <= j < offset+d) for j in range(n)]+[F(-1)]
        rows.extend([r, [-v for v in r]])
    for k in range(d):
        r = [x[k] for x in a]+[-x[k] for x in b]+[F(speed)]
        rows.extend([r+[F(e)],[-v for v in r]+[F(e)]])
    return rows


def solve(rows):
    n = len(rows)
    require(all(len(row) == n+1 for row in rows))
    r = [list(row) for row in rows]
    for j in range(n):
        k = next(i for i in range(j,n) if r[i][j])
        r[k],r[j] = r[j],r[k]
        r[j] = [x / r[j][j] for x in r[j]]
        for i in range(n):
            if i != j and r[i][j]:
                r[i] = [x-r[i][j]*y for x,y in zip(r[i],r[j])]
    return [-z[-1] for z in r]


def broken(rows,x):
    return [k for k,r in enumerate(rows) if dot(r, x+[F(1)]) < 0]


def total(rows, weights):
    return [sum(rows[i][j]*a for i,a in weights.items()) for j in range(len(rows[0]))]


def dual(d,e):
    a,b = panels(d,e)
    alpha = [F(2,d+1)]+[F(1,d+1)]*(d-1)
    beta = alpha[::-1]
    n = 2*d+1
    weight = F(d,d-1)*(4-2*e)
    lo = {i:weight for i in range(1,d)}
    lo.update({n+2:dot(beta,a[0]),n+3:dot(beta,b[0])})
    lo.update({n+5+2*i:x for i,x in enumerate(beta)})
    hi = {i:weight for i in range(d+1,2*d)}
    hi.update({n+1:dot(alpha,a[0]),n+4:dot(alpha,b[0])})
    hi.update({n+6+2*i:x for i,x in enumerate(alpha)})
    require(len(lo) == len(hi) == n and len(lo.keys() | hi.keys()) == 2*n)
    require(min(*lo.values(),*hi.values()) > 0)
    return lo,hi


def check(d,e):
    n = 2*d+1
    lo,hi = dual(d,e)
    r = system(d,e,8)
    require(len(r) == 4*d+6)
    require(total(r,lo) == [0]*(n-1)+[8,-2])
    require(total(r,hi) == [0]*(n-1)+[-8,6])
    deletions = {}
    for support,t,sign in [(lo,F(1,4),-1),(hi,F(3,4),1)]:
        v = solve([r[i] for i in support])
        require(v[-1] == t and not broken(r,v))
        for i in support:
            # Place the trial time just beyond the respective endpoint.
            delta = F(1,800)
            for _ in range(40):
                time_row = [F(0)]*(n-1)+[F(1),-(t+sign*delta)]
                x = solve([r[j] for j in support if j != i]+[time_row])
                if broken(r,x) == [i]:
                    break
                delta /= 2
            require(x[-1] == t+sign*delta and broken(r,x) == [i])
            deletions[i] = x
    speed = max(8*deletions[i][-1] for i in lo)
    require(0 < speed < 2)
    short = system(d,e,speed)
    require(total(short,{**lo,n:speed}) == [0]*n+[speed-2])
    for i in lo:
        x = deletions[i]
        require(broken(short,x[:-1]+[8*x[-1]/speed]) == [i])
    v = solve([r[i] for i in lo])
    require(broken(short,v[:-1]+[2/speed]) == [n])
    return deletions, speed


if __name__ == "__main__":
    print("dimension  endpoint  both  empty  tolerances")
    for d in range(2,11):
        for e in (0,1):
            _, speed = check(d,e)
            if d == 3:
                require(speed == F(199,100))
        print(f"{d:9d}{2*d+1:10d}{4*d+2:6d}{2*d+2:7d}  0 and 1")
    print("Verified 18 exact constructions including every required deletion.")
