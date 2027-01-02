"""Test the two-symbol offline rule from its constraints, without sampling.

The possible changes to all the hidden entries, including a change of key,
form the nullspace of a reduced matrix. We compute how many key dimensions
can vary when a team has fixed its view. Uniform linear fibers imply that
two dimensions mean privacy, one means a leak, and zero means recovery.
This check does not implement the line-splitting proof.
"""
from finite import antichains, elts, rank, require
from fractions import Fraction as F


def check(n, groups, p, teams, reuse=False):
    # Columns 0,1 are the two key symbols. Column i+2 is the anchor R_i.
    owners = [0, 0] + [1 << i for i in range(n)]
    rows = []
    for group in groups:
        intercept, slope = {0:-1}, {1:-1}
        for i in elts(group):
            k = len(owners)
            owners.append(1 << i)
            intercept[2+i], intercept[k], slope[k] = 1, -i, 1
        rows.extend([intercept, slope])
    if reuse:
        rows.append({2:1,3:-1})  # A deliberately broken scheme.
    require(rank(rows,p,2)==len(rows), "incompatible secret or redundant equations")
    for i in range(n):
        require(owners.count(1<<i)==1+sum((a>>i)&1 for a in groups), "local load")
    cases = 0
    for t in teams:
        hidden = [{k:v for k,v in row.items() if not (t & owners[k])} for row in rows]
        free = 2 - rank(hidden,p,0) + rank(hidden,p,2)
        expected = 0 if any(g & t == g for g in groups) else 2
        require(free == expected, f"team {t} has {free} free key dimensions, expected {expected}")
        cases += 1
    return cases


def pad(n, groups):
    """Test the page 16 implication with our own scheme as the uniform input.

    Give each short group its own new people, then hold all of their
    shares fixed. Check the original qualification predicate directly.
    This is not a verification of any other author's scheme.
    """
    width = max([2]+[g.bit_count() for g in groups])
    count, padded = n, []
    for g in groups:
        extra = width - g.bit_count()
        padded.append(g | (((1 << extra)-1) << count))
        count += extra
    require(count <= 53 and all(g.bit_count() == width for g in padded), "padded sizes")
    require(all(sum(g>>i & 1 for g in groups)==sum(g>>i & 1 for g in padded)
                for i in range(n)), "changed local degree")
    require(all(sum(g>>i & 1 for g in padded)==1 for i in range(n, count)), "extra degree")
    fixed = (1<<count) - (1<<n)
    teams = []
    for t in range(1<<n):
        u = t | fixed
        require(any(g & t == g for g in groups)==any(g & u == g for g in padded),
                "membership after padding")
        teams.append(u)
    return check(count, padded, 53, teams), int(count>n)


def grid():
    # Read the guide literally. The addresses in a triple are a,a+v,a+2v.
    def pos(c,x,y):
        return 1 << (25*c+5*(x%5)+y%5)
    groups = [sum(pos(c,x+c*u,y+c*v) for c in range(3))
              for x in range(5) for y in range(5) for u,v in [(0,0),(1,0),(0,1)]]
    require(len(set(groups))==75, "wrong number of triples")
    require(all(sum((g>>i)&1 for g in groups)==3 for i in range(75)), "wrong degree")
    require(len({g & ~(1<<i) for g in groups for i in elts(g)})==225, "repeated pair")
    full = (1<<75)-1
    classes = [((1<<25)-1) << (25*c) for c in range(3)]
    teams = set(groups + [full ^ c for c in classes])
    # Also test the 48 remaining people after deleting the three leaves
    # from the prefix of 51, with each possible first center X.
    for i in range(75):
        center,first = 1<<i,i//25
        leaves = sum(g & classes[(first+1)%3] for g in groups if g & center)
        t = (full ^ classes[first] ^ leaves) | center
        require(t.bit_count()==48 and not any(g&t==g for g in groups), "bad privacy team")
        teams.add(t)
    require(len(teams)==153, "missing test team")
    m = 47 - 2*3 + 2
    require(3-F(2*3,m+3)==F(66,23) and F(3+1,2)==2, "guide numbers")
    return check(75,groups,79,sorted(teams))


if __name__ == "__main__":
    cases = families = compared = extended = 0
    for n,p in ((1,2),(2,2),(3,3),(4,5),(5,5)):
        for groups in antichains(n):
            cases += check(n,groups,p,range(1<<n))
            tested, added = pad(n, groups)
            compared += tested
            extended += added
            families += 1
    require(families == 2+5+19+167+7580, "missing family")
    print(f"{cases} teams in {families} families on one to five people.")
    require(compared==cases and extended>0, "padding coverage")
    print(f"{compared} conditioned team tests over F_53. {extended} families needed extra people.")
    print(f"{grid()} selected teams on the 75-person grid over F_79.")
    try:
        check(2,[3],3,[1],reuse=True)
    except AssertionError as err:
        require(str(err)=="team 1 has 1 free key dimensions, expected 2", "unrelated failure")
        print("Rejected the extra equality R_0 = R_1. One key dimension leaks.")
    else:
        raise AssertionError("missed an information leak")
