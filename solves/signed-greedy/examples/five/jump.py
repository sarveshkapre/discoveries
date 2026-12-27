"""Short verification of the eight jumps in five.md. Indices and terms start at one."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

a = [1, 2, 3, 4]
marked = set()
while len(a) < 198:
    p, q, r, s = a[-4:]
    w = 13*p - 13*q - 17*r + 21*s
    x = s+1
    while x in marked or w-3*x == x or w-3*x in a:
        x += 1
    a.append(x)
    marked.add(w-3*x)
assert a[-4:] == [307,310,311,395]
assert max(marked) == 345
assert max(x-y for y,x in zip(a,a[1:])) == 84
n, X, G, t = len(a), a[-1], 84, 3
for i in range(9):
    assert t in (2,3) and G >= 84 and X+34-13*G < 1
    D = 17*G - 13*t - 3
    h, r = divmod(D,3)
    print(n, X, G, t, D, r)
    if r == 2:
        break
    next_G = h-5 if r == 0 else h-1
    assert next_G > max(37, G)
    n, X, G, t = n+2*h+3, X+D+(4-r)+next_G, next_G, 2+r
assert (n,X,G,t,D,r) == (206815004,413629963,85159067,2,1447704110,2)
