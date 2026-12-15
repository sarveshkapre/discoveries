"""Check false cuts directly against the maximal false words of a circuit."""
from itertools import product
from random import Random


def value(wiring, outputs, raw):
    state = 0
    while True:
        new = 0
        for gate,(left,right) in enumerate(wiring):
            l = raw >> (2*gate) & 1 or state & left
            r = raw >> (2*gate+1) & 1 or state & right
            if l and r:
                new |= 1 << gate
        if new == state:
            return bool(new & outputs)
        assert not state & ~new
        state = new


def cut_masks(wiring, outputs):
    k = len(wiring)
    fibers = {}
    for orient in range(1 << k):
        active = outputs
        while True:
            next_set = active
            for g in range(k):
                if active >> g & 1:
                    next_set |= wiring[g][orient >> g & 1]
            if next_set == active:
                break
            active = next_set
        mask = sum(1 << (2*g+(orient >> g & 1)) for g in range(k) if active >> g & 1)
        fibers[mask] = fibers.get(mask,0) + 1
    assert all(count == 1 << (k-mask.bit_count()) for mask,count in fibers.items())
    return set(fibers)


def audit(wiring, outputs):
    k = len(wiring)
    all_raw = (1 << (2*k))-1
    tables = [value(wiring,outputs,b) for b in range(all_raw+1)]
    maximal = {all_raw^b for b,t in enumerate(tables) if not t and
               all(tables[b | (1 << j)] for j in range(2*k) if not b >> j & 1)}
    masks = cut_masks(wiring,outputs)
    assert maximal == masks
    if len(masks)==1 << k:
        assert tables == [any(b >> (2*g) & 3 == 3 for g in range(k)) for b in range(all_raw+1)]
    return len(masks)


def family(k, readers):
    wiring = [(0,0)] + [(1,0)]*readers + [(0,0)]*(k-1-readers)
    assert audit(wiring,(1 << k)-2) == (1 << k)-(1 << (k-readers-1))
    if readers != k-1:
        return
    # Check the positive fooling set and the k+1 direct bicliques on false words.
    d1 = 1 << 3
    core = 3 | d1
    pairs = [(x,core^x) for x in range(core+1) if x & ~core == 0 and x not in (0,core)]
    for i in range(2,k):
        c,d = 1 << (2*i), 2 << (2*i)
        pairs.extend([(c,d),(d,c)])
    outputs = (1<<k)-2
    assert len(pairs)==2*k+2
    for a,b in pairs:
        assert not value(wiring,outputs,a) and not value(wiring,outputs,b)
        assert value(wiring,outputs,a|b)
    for i,(a,b) in enumerate(pairs):
        for c,d in pairs[:i]:
            assert not (value(wiring,outputs,a|d) and value(wiring,outputs,b|c))
    def ports(word):
        left = sum(1<<j for j in range(1,k) if word >> (2*j) & 1 or word & 3 == 3)
        right = sum(1<<j for j in range(1,k) if word >> (2*j+1) & 1)
        a,b,some_d = bool(word & 1), bool(word & 2), bool(right)
        return left | (int(a)<<k) | (int(b)<<(k+1)), right | (int(b and some_d)<<k) | (int(a and some_d)<<(k+1))
    if k <= 5:
        truth = [value(wiring,outputs,w) for w in range(1<<(2*k))]
        false = [(w,*ports(w)) for w,t in enumerate(truth) if not t]
        for x,l,r in false:
            assert not l & r
            for y,m,n in false:
                assert bool((l & n) | (r & m)) == truth[x|y]


def formula_sharp(k, roots):
    children = k-roots
    w = [(0,0)]*k
    w[children] = ((1 << children)-1,0)
    result = audit(w,((1 << k)-1)^((1 << children)-1))
    assert result == (1 << (k-1)) + (1 << (roots-1))


if __name__ == "__main__":
    tiny = 0
    for k in (1,2,3):
        choices = [[mask for mask in range(1<<k) if not mask >> g & 1] for g in range(k)]
        for raw in product(*(opts for g in range(k) for opts in (choices[g],choices[g]))):
            w = list(zip(raw[::2],raw[1::2]))
            for output in range(1,1<<k):
                audit(w,output)
                tiny += 1
    rng = Random(623)
    for k in range(3,7):
        for trial in range(40):
            w = [tuple(rng.randrange(1<<k) & ~(1<<g) for _ in range(2)) for g in range(k)]
            audit(w,rng.randrange(1,1<<k))
    print("cut fibers and exact maximal false masks:",tiny,"tiny cases and 160 larger random feedback diagrams",flush=True)
    for k in range(2,8):
        for f in range(1,k): family(k,f)
        for r in range(1,k+1): formula_sharp(k,r)
        print("budget",k,"fanout and formula-root bounds attained; extremal rank",(1<<k)-1,flush=True)
