# Complete check of the two transition tables. Python 3.9+, no imports.
def step(S, h, b, M):
    out = set()
    for R in S:
        a = list(R)
        for _ in range(h + M*b):
            a = [(x-y) % (2*M) for x,y in zip(a+[0], [0]+a)]
        for d in (0, 1):
            v = a[d::2]
            while v and v[-1] == 0:
                v.pop()
            if not v:
                return frozenset()       # permanent failure
            out.add(tuple(v))
    return frozenset(out)

# Each word is read right to left in ordinary binary notation.
go = dict(L='LB', B='AD', A='BE', E='ED',
          D='DD', I='DE', J='DA', H='HE')
def check(M, h):
    if M == 16:
        start = {1:'L', 5:'I', 9:'J', 13:'I', 15:'J'}
    else:
        start = {1:'H', 5:'I', 7:'I'}
    todo = [(frozenset([(1,)]), start.get(h,'D'))]
    seen = set(todo)
    for S, state in todo:
        U, visited = S, set()
        while U and U not in visited and all(R[0] for R in U):
            visited.add(U)
            U = step(U,h,0,M)
        if M == 16 and U not in visited and len(visited) > 5:
            raise ValueError('late zero')
        if (U in visited) != (state in 'LABEH'):
            raise ValueError((M,h,S,state))
        for b in (0, 1):
            pair = step(S,h,b,M), go[state][b]
            if pair not in seen:
                seen.add(pair)
                todo.append(pair)
    return len(seen)

for M in (8, 16):
    counts = [check(M,h) for h in range(1,M+1)]
    print(M, counts, sum(counts))
