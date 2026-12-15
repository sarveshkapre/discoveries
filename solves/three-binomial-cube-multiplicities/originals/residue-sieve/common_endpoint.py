"""Exact interpolation test for supports (0,b_i), allowing negative offsets."""
import argparse
import itertools
from collections import Counter
from math import gcd, prod


def determinant(rows):
    (a,b,c), (d,e,f), (g,h,i) = rows
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def certify(widths):
    # Shift the shared endpoint to 0. Only nonzero offsets are enumerated.
    locations = Counter(k*b for b in widths for k in (1,2,3))
    nodes = (0, *locations)
    if len(nodes) <= 8:
        return "at most eight nodes"
    derivatives = {t:prod(t-s for s in nodes if s!=t) for t in nodes}
    quadratics = []
    for b in widths:
        if any(locations[k*b] != 1 for k in (1,2,3)):
            continue
        c0 = derivatives[b]*derivatives[3*b]
        c1 = 3*derivatives[2*b]**2
        if len(nodes) == 9:
            if c0 != c1:
                return "nine-node coefficient contradiction"
        else:
            # Coordinates are u², uv, v², in that order.
            quadratics.append((c0-c1,4*b*(c0-c1),b*b*(4*c0-3*c1)))
    if len(quadratics) == 3:
        if determinant(quadratics):
            return "three independent quadratics"
        for p,q in itertools.combinations(quadratics,2):
            a,b,c = p
            d,e,f = q
            # Any solution vector lies on the Veronese conic y²=xz.
            x, y, z = b*f-c*e, c*d-a*f, a*e-b*d
            if y*y != x*z:
                return "two inconsistent quadratics"
    return "inconclusive"


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("span",type=int)
    limit=parser.parse_args().span
    counts=Counter()
    survivors=[]
    for widths in itertools.combinations(range(-limit,limit+1),3):
        if 0 in widths or max(0,*widths)-min(0,*widths)>limit:
            continue
        # Clearing the gcd and reversing all signs preserve order at a positive root.
        if gcd(*widths)>1 or widths>tuple(-x for x in reversed(widths)):
            continue
        verdict=certify(widths)
        counts[verdict]+=1
        if verdict=="inconclusive":
            survivors.append(widths)
    print(f"Primitive distinct nonzero offsets up to simultaneous reversal; span <= {limit}")
    for verdict, count in sorted(counts.items()):
        print(f"{verdict}: {count}")
    print(f"Survivors: {len(survivors)}. First 30: {survivors[:30]}")


if __name__=="__main__":
    main()
