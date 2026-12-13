"""Test the odd discrepancy with exact matching counts on the original graph.

For degree d=2k, the value obtained by polynomial extrapolation at r is
sum_{i=1}^{d+1} (-1)^{i+1} binom(d+1,i) T(r+i,k).
The script uses no rotation quotient and no template enumeration.
"""
from math import comb
from verify import board, matching_counts

def check(r):
    k = 2*r + 1
    degree = 2*k
    counts = [matching_counts(board(n, False), k)[k]
              for n in range(r, r + degree + 3)]
    # Differences from all the adjacent boards, including one control
    # stencil entirely beyond the exceptional size.
    row = counts
    for _ in range(degree):
        row = [y - x for x, y in zip(row, row[1:])]
    expected = 1
    for j in range(k):
        expected *= 6*j+3
    gap = (2**r)*comb(r+1, 2)
    assert row == [expected - gap, expected, expected], row
    print(f"k={k} n={r} actual={counts[0]} extrapolation={counts[0]+gap} "
          f"gap={row[1]-row[0]} control={row[2]-row[1]}", flush=True)

if __name__ == "__main__":
    for r in range(1, 5):
        check(r)
