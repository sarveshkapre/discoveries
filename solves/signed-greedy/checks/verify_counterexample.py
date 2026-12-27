"""Independent arithmetic check of Thanh 1.20 counterexample. Standard library."""
from itertools import chain

if not __debug__:
    raise RuntimeError("Run with assertions enabled, without -O.")

C = (-15, 13, 2, 16, -12, -3)
assert sum(C) == 1

def direct(limit):
    """Use the original unshifted positive terms and recompute f, R1 to R3."""
    a = [1, 2, 3, 4, 5]
    occupied = set(a)
    marks = set()
    for x in range(6, limit + 1):
        w = sum(i*j for i,j in zip(C, a[-5:]+[x]))
        if x not in marks and w != x and w not in occupied:
            a.append(x)
            occupied.add(x)
            marks.add(w)
    return a, marks

def table(prefix, trials, keep):
    values = []
    a = list(prefix)
    for x in trials:
        values.append(sum(i*j for i,j in zip(C, a[-5:]+[x])))
        if x in keep:
            a.append(x)
    return values, a[-5:]

HEAD = [1, 3, 4, 5, 7, 10, 11, 13, 16]
CORE = [0, 2, 5]
TAIL = [-10, -9, -8, -7, -6, -4, -3, -2, 0]
def check_tables():
    # All expressions in fixed target rows are affine in g. Two values suffice.
    for g in (50, 52):
        v, end = table([-g-4, -g-3, -g-2, -g, 0],range(1,17), HEAD)
        assert v == [14-16*g, 1, -2, 2*g-2, 15*g-13, 5, 2, 4,
                     1, -2, -24, 11, 8, 14, 11, 8]
        assert end == [17+k for k in (-10, -7, -6, -4, -1)]
    v,end = table([-10,-7,-6,-4,-1], range(6), CORE)
    assert v == [-5,0,-3,3,0,-3]
    assert end == [6+k for k in (-10,-7,-6,-4,-1)]
    assert [k-12 for k in (-9,-6,-5,-3,0)] == [-21,-18,-17,-15,-12]
    v,end = table([-21,-18,-17,-15,-12],range(-11,1), TAIL)
    assert v == [-16,-19,-26,8,22,6,-8,-11,-22,-5,-2,-5]
    assert end == [-6,-4,-3,-2,0]
    assert table(end, [0,1], [])[0] == [0,-3]
    print('All three trial tables and the final gap coefficients agree.')

def check_blocks(steps):
    a,marks = direct(500)
    assert len(a)==213 and a[-6:]==[444,446,447,448,450,500]
    assert max(marks)==492
    print('Original convention:', len(a), 'terms, last six', a[-6:], 'max mark', max(marks))
    expected = list(a)
    s,g = 499,50
    for n in range(steps):
        assert s == 249+250*5**n-2*n
        assert len(expected) == 213+4*n+375*(5**n-1)//4
        assert g == 50*5**n
        e = s+15*g-2
        start = len(expected)
        for x in chain((s+k for k in HEAD),
                       (s+q+k for q in range(17,15*g-18,6) for k in CORE),
                       (e+k for k in TAIL),
                       [e+5*g]):
            expected.append(1+x)
        assert len(expected)-start == 15*g//2+4
        assert expected[-6:]==[1+e+k for k in [-6,-4,-3,-2,0,5*g]]
        s,g = e+5*g,5*g
        print('n =', n+1, 'positive term index', len(expected), 'positive value', s+1, 'gap',g)
    actual,marks = direct(s+1)
    assert actual == expected and max(marks) <= s+1
    print('All', len(actual), 'terms and all intervening rejections agree with the predicted pattern.')
    print('This is a finite check. The all-block induction is in Counterexample.md.')

if __name__=='__main__':
    check_tables()
    check_blocks(5)
