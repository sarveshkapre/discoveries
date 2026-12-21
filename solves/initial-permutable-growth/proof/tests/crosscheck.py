def mul(X, Y):
    cols = list(zip(*Y))
    return [[sum(a*b for a,b in zip(r,c)) for c in cols] for r in X]

A = B = [[1]]
for h in range(1, 9):
    X, Y, Z, T = mul(A,A), mul(A,B), mul(B,B), mul(B,A)
    zero = [0]*len(A)
    A = [r+zero for r in X] + [r+zero for r in T]
    B = [r+s for r,s in zip(Y,Z)] + [s+r for r,s in zip(Y,Z)]

v = [1]*256
for i in range(9):
    w = [sum(a*b for a,b in zip(r,v)) for r in B]
    if i < 8:
        v = w
assert all(1624**256*x < 1000**256*y for x,y in zip(v,w))
assert all(1000**255*y < 1628**255*x for x,y in zip(v,w))

# Stronger integer multipliers used in the Lean proof.
lo, hi = 16241**256 // 10000**256, 16274**255 // 10000**255 + 1
assert len(v) == len(w) == 256
assert all(x > 0 and lo*x <= y <= hi*x for x,y in zip(v,w))
assert 1624**256 < lo*1000**256 and hi*1000**255 < 1628**255
print("Confirmed all 256 coordinates.")
