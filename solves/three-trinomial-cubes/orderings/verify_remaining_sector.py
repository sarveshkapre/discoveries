"""Rational interval proof for the six bounds in remaining-sector.md."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

# Use the same directed logarithm as the interpolation certificate. Loading
# an explicit sibling path also works in Python's isolated mode.
previous = run_path(str(Path(__file__).with_name('verify_four_test_region.py')))
log_lower, UNIT = previous['log_lower'], previous['UNIT']
THIRD = F(1, 3)


def log_bound(x):
    return log_lower(x.numerator, x.denominator)


def scaled_log(s, c):
    # log(1+s*c)/s decreases with s for either sign of c, and increases
    # with c. s is the positive upper endpoint, including boxes abutting 0.
    return log_bound(1+s*c)/s


def cube_bound(sl, sh, ul, uh, region):
    """Lower bound for twice the log contribution, including the internal cube."""
    if region == 'large low exponent':
        base = F(5, 32)
        rl, rh = (base+(THIRD-base)*u for u in (ul, uh))
        vl, vh = rl-sh, rh-sl
    elif region == 'near first short gap':
        vl, vh = ul/40, uh/40
        rl, rh = sl+vl, sh+vh
    else:
        # r=s+(1/3-s)*u, v=r-s.
        vl, vh = (THIRD-sh)*ul, (THIRD-sl)*uh
        rl, rh = sl+(THIRD-sl)*ul, sh+(THIRD-sh)*uh
    h = max(F(0), F(7, 80)-F(9, 8)*sh) if region == 'raised upper pair' else F(0)
    m = F(1, 240) if region == 'raised last input' else F(0)

    ai = 10*sl*(7-sh+10*sl**2)/((1-3*sl)*(1-2*sl)*(2-sl)*(3-2*sl))
    bi = 5*(14-41*sh+32*sl**2)/(6*(1-3*sl)**2*(2-3*sl))
    internal = log_bound(1+ai)+scaled_log(sh, bi)

    # The pure power is 3r. pmax bounds 1-3r from above.
    pmax = 1-3*rl
    low_a = log_bound(1+2*sl/(pmax*(sh+3*vh)))
    low_b = scaled_log(sh,(1-2*sh)/(3*pmax*vh))
    rest = 0
    first_terms = []
    # j is the number of upper inputs and i the number of the larger one.
    for j in range(1, 4):
        for i in range(j+1):
            offset = j*h+i*m
            x = j+offset+(3-j)*rl
            if x<=1 or x<=3*sh:
                return None
            b = (1-2*sl)/((x-1)*(x-3*sh))
            if sh*b>=1:
                return None
            rest += scaled_log(sh,-b)
            z = 1-2*sh/((x-1)*(x-2*sh))
            if j==1:
                gap = offset+2*vl
                lb = None
                if gap>0:
                    xmax = 1+offset+2*rh
                    lb = log_bound((1+2*sl/(xmax-2*sl))*gap/(gap+2*sh))
                if z>0:
                    lb = max(lb,log_bound(z)) if lb is not None else log_bound(z)
                first_terms.append(lb)
            else:
                if z<=0:
                    return None
                rest += log_bound(z)

    # Near r=s the two j=1 A factors can vanish in the proxy. Cancel their
    # r-s factors against two copies of the B factor at 3r before bounding.
    mixed = (1+sl/pmax)*(sl+3*vl)*(1+2*rl)/(3*rh*(1+2*vh))
    combined = (1-2*sh)*low_b+2*log_bound(mixed) if mixed>0 else None
    if all(x is not None for x in first_terms):
        separate = low_b+sum(first_terms)
        combined = max(combined,separate) if combined is not None else separate
    if combined is None:
        return None
    return internal+2*(low_a+combined+rest)


def certify(region, sl, sh, target):
    stack = [(sl,sh,F(0),F(1),0)]
    leaves = max_depth = 0
    while stack:
        l,r,u,v,depth = stack.pop()
        lower = cube_bound(l,r,u,v,region)
        if lower is not None and lower>2*target*UNIT:
            leaves += 1
            max_depth = max(depth,max_depth)
            continue
        if depth>=48:
            raise ValueError(f'Uncertified box in {region}: {(l,r,u,v)}')
        if 8*(r-l)>v-u:
            mid = (l+r)/2
            stack.extend(((l,mid,u,v,depth+1),(mid,r,u,v,depth+1)))
        else:
            mid = (u+v)/2
            stack.extend(((l,r,u,mid,depth+1),(l,r,mid,v,depth+1)))
    print(f'{region}: {leaves} certified boxes, depth {max_depth}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for name,target in [('unrestricted proxy',-F(1,12)),
                        ('near first short gap',F(1,12)),
                        ('raised last input',F(1,12))]:
        certify(name,F(10,131),F(25,323),target)
    certify('raised upper pair',F(0),F(7,90),0)
    certify('unrestricted first test',F(25,323),F(1,4),0)
    certify('large low exponent',F(0),F(7,90),0)
