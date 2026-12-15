"""Maximize the two trace counts recursively over ordered formula forests."""

from check_feedback_field_rank import cut_supports, extended_masks


def counts(m, n):
    """Each gate partitions the remaining forest across its two arms."""
    best = [1]
    rooted = [0]
    for t in range(1,n+1):
        rooted.append(max(best[i] + best[t-1-i] +
                          (m-2)*best[i]*best[t-1-i] for i in range(t)))
        best.append(max(rooted[i]*best[t-i] for i in range(1,t+1)))
    assert best == [m**j for j in range(n+1)]
    known = {(0,0): 1}
    for b in range(1,n+1):
        for r in range(1,b+1):
            value = max(rooted[j]*known.get((b-j,r-1),0)
                        for j in range(1,b-r+2))
            assert value == (m-1)*m**(b-1) + m**(r-1)
            known[b,r] = value
    return known


def main():
    binary, ternary = (counts(m,60) for m in (2,3))
    for b in range(1,9):
        for r in range(1,b+1):
            # One root reads all the nonroot gates on one arm.
            a = b-r
            wires = [(0,0)]*b
            wires[a] = ((1<<a)-1,0)
            out = ((1<<r)-1) << a
            assert len(cut_supports(wires,out)) == binary[b,r]
            assert len(extended_masks(wires,out)) == ternary[b,r]
    print('Formula maxima for 1,830 size and root counts through 60 gates.')
    print('Binary and ternary extremal diagrams checked directly through 8 gates.')


if __name__ == '__main__':
    main()
