"""Brute-force disjoint line recoveries for projective multiplicities through width ten."""
from functools import cache
from itertools import combinations_with_replacement


@cache
def best(reads):
    if not reads:
        return 0
    first, rest = reads[0], reads[1:]
    if first == 0:
        return 1 + best(rest)
    options = [best(rest)]
    for i, line in enumerate(rest):
        if line != first:
            options.append(1 + best(rest[:i] + rest[i+1:]))
    return max(options)


def main():
    tested = 0
    # Direction zero is the target. Two distinct off-target lines span the plane.
    for width in range(11):
        for reads in combinations_with_replacement(range(6), width):
            target = reads.count(0)
            largest_other = max(reads.count(i) for i in range(1,6))
            expected = min((width+target)//2, width-largest_other)
            assert best(reads) == expected
            tested += 1
    print(f'{tested} multiplicity profiles across six rational directions: exhaustive matching agrees with both capacity bounds.')


if __name__=='__main__':
    main()
