#!/usr/bin/env python3
"""Reference implementation for Pan--Skandera--Wang Conjecture 7.8.

Conventions
-----------
Permutations are tuples in one-line notation, with positions and values numbered from 1.
The Northwest rank function is

    R_w(p,q) = #{i <= p : w_i <= q}.

For this convention, u <= v in (strong) Bruhat order iff
R_u(p,q) >= R_v(p,q) for every 1 <= p,q <= n-1.

This module contains two independently organized implementations of f_n:

* f_direct: literal transcription of Algorithm 7.5 using full one-line words and inss.
* f_parity_coordinates: computes the odd-position and even-position subsequences of the
  image separately.  In parity coordinates, inss only inserts the new maximum into one
  coordinate permutation, so this implementation never calls inss.

It also contains two Bruhat tests:

* bruhat_rank: Northwest rank-matrix criterion, with a failing (p,q) certificate.
* bruhat_sorted_prefix: componentwise comparison of sorted prefixes.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable, Iterator, Sequence

Permutation = tuple[int, ...]


@dataclass(frozen=True)
class BruhatCertificate:
    holds: bool
    p: int | None = None
    q: int | None = None
    rank_left: int | None = None
    rank_right: int | None = None

    def require_failure(self) -> tuple[int, int, int, int]:
        if self.holds or None in (self.p, self.q, self.rank_left, self.rank_right):
            raise ValueError("certificate does not contain a failure")
        return self.p, self.q, self.rank_left, self.rank_right  # type: ignore[return-value]


def validate_permutation(w: Sequence[int]) -> Permutation:
    w = tuple(int(x) for x in w)
    n = len(w)
    if n == 0 or sorted(w) != list(range(1, n + 1)):
        raise ValueError(f"not a permutation of 1..{n}: {w}")
    return w


def in_A(w: Sequence[int]) -> bool:
    """Return whether w lies in A_n = S_[1,t] x S_[t+1,n], t=floor(n/2)."""
    try:
        w = validate_permutation(w)
    except ValueError:
        return False
    n = len(w)
    t = n // 2
    return set(w[:t]) == set(range(1, t + 1)) and set(w[t:]) == set(range(t + 1, n + 1))


def in_A_tilde(w: Sequence[int]) -> bool:
    """Return whether w lies in the paper's auxiliary tilde A_n.

    Warning: reverse-complement maps A_n to this set only when n is odd.  Algorithm 7.5
    uses tilde A_{n-1} only in that odd-size case.
    """
    try:
        w = validate_permutation(w)
    except ValueError:
        return False
    n = len(w)
    t = n // 2
    return (
        set(w[: t + 1]) == set(range(1, t + 2))
        and set(w[t + 1 :]) == set(range(t + 2, n + 1))
    )


def in_B(w: Sequence[int]) -> bool:
    """Return whether positions and values have the same parity."""
    try:
        w = validate_permutation(w)
    except ValueError:
        return False
    return all(((i + 1) - value) % 2 == 0 for i, value in enumerate(w))


def reverse_complement(w: Sequence[int]) -> Permutation:
    w = validate_permutation(w)
    n = len(w)
    return tuple(n + 1 - value for value in reversed(w))


def insert_max(w: Sequence[int], position: int) -> Permutation:
    """Insert n+1 immediately before the old entry in 1-based position `position`.

    position=n+1 appends the new maximum.
    """
    w = validate_permutation(w)
    n = len(w)
    if not 1 <= position <= n + 1:
        raise ValueError(f"position must lie in 1..{n+1}")
    a = position - 1
    return w[:a] + (n + 1,) + w[a:]


def insertion_swap(w: Sequence[int], position: int) -> Permutation:
    """The paper's inss_position map.

    It is defined exactly when n+1-position is even.  After inserting n+1, consecutive
    pairs in the old suffix beginning at `position` are swapped.
    """
    w = validate_permutation(w)
    n = len(w)
    if not 1 <= position <= n + 1:
        raise ValueError(f"position must lie in 1..{n+1}")
    if (n + 1 - position) % 2:
        raise ValueError("inss is undefined: n+1-position must be even")
    a = position - 1
    out = list(w[:a])
    out.append(n + 1)
    suffix = w[a:]
    if len(suffix) % 2:
        raise AssertionError("valid inss suffix must have even length")
    for i in range(0, len(suffix), 2):
        out.extend((suffix[i + 1], suffix[i]))
    return tuple(out)


_F4: dict[Permutation, Permutation] = {
    (1, 2, 3, 4): (1, 2, 3, 4),
    (1, 2, 4, 3): (1, 4, 3, 2),
    (2, 1, 3, 4): (3, 2, 1, 4),
    (2, 1, 4, 3): (3, 4, 1, 2),
}


def _delete_max(w: Permutation) -> tuple[Permutation, int]:
    n = len(w)
    position = w.index(n) + 1
    return w[: position - 1] + w[position:], position


def f_direct(w: Sequence[int]) -> Permutation:
    """Literal recursive implementation of Algorithm 7.5."""
    w = validate_permutation(w)
    n = len(w)
    if n < 4:
        raise ValueError("the paper defines f_n recursively from f_4; require n>=4")
    if not in_A(w):
        raise ValueError(f"input is not in A_{n}: {w}")
    if n == 4:
        return _F4[w]

    deleted, position = _delete_max(w)
    if n % 2 == 1:
        # n=2k+1; position lies in k+1,...,2k+1.
        k = (n - 1) // 2
        return insertion_swap(f_direct(deleted), 2 * (position - k) - 1)

    # n=2k+2.  The deleted word lies in tilde A_{n-1}; n-1 is odd, so
    # reverse-complement sends it to A_{n-1}.
    k = (n - 2) // 2
    base = reverse_complement(f_direct(reverse_complement(deleted)))
    return insertion_swap(base, 2 * (position - k - 1))


def _insert_max_normalized(w: Permutation, position: int) -> Permutation:
    """Insert len(w)+1 into an ordinary coordinate permutation."""
    if sorted(w) != list(range(1, len(w) + 1)):
        raise ValueError("coordinate is not a normalized permutation")
    if not 1 <= position <= len(w) + 1:
        raise ValueError("invalid insertion position")
    a = position - 1
    return w[:a] + (len(w) + 1,) + w[a:]


def _coordinate_reverse_complement(w: Permutation) -> Permutation:
    m = len(w)
    return tuple(m + 1 - value for value in reversed(w))


def _f_parity_coordinate_pair(w: Permutation) -> tuple[Permutation, Permutation]:
    """Return normalized odd-position and even-position coordinates of f_n(w).

    If v=f_n(w), the first result is ((v_1+1)/2,(v_3+1)/2,...), and the second is
    (v_2/2,v_4/2,...).  This routine does not use insertion_swap.
    """
    n = len(w)
    if n == 4:
        # In parity coordinates the base map is simply the two A_4 blocks.
        return tuple(w[:2]), tuple(value - 2 for value in w[2:])

    deleted, position = _delete_max(w)
    if n % 2 == 1:
        k = (n - 1) // 2
        odd, even = _f_parity_coordinate_pair(deleted)
        return _insert_max_normalized(odd, position - k), even

    k = (n - 2) // 2
    transformed_input = reverse_complement(deleted)
    odd, even = _f_parity_coordinate_pair(transformed_input)
    odd = _coordinate_reverse_complement(odd)
    even = _coordinate_reverse_complement(even)
    even = _insert_max_normalized(even, position - k - 1)
    return odd, even


def f_parity_coordinates(w: Sequence[int]) -> Permutation:
    """Independent parity-coordinate implementation of f_n."""
    w = validate_permutation(w)
    n = len(w)
    if n < 4:
        raise ValueError("require n>=4")
    if not in_A(w):
        raise ValueError(f"input is not in A_{n}: {w}")
    odd, even = _f_parity_coordinate_pair(w)
    out: list[int] = []
    for i in range(max(len(odd), len(even))):
        if i < len(odd):
            out.append(2 * odd[i] - 1)
        if i < len(even):
            out.append(2 * even[i])
    return tuple(out)


def northwest_rank(w: Sequence[int], p: int, q: int) -> int:
    w = validate_permutation(w)
    n = len(w)
    if not 0 <= p <= n or not 0 <= q <= n:
        raise ValueError("p and q must lie in 0..n")
    return sum(value <= q for value in w[:p])


def southwest_rank(w: Sequence[int], p: int, q: int) -> int:
    w = validate_permutation(w)
    n = len(w)
    if not 0 <= p <= n or not 1 <= q <= n + 1:
        raise ValueError("p must lie in 0..n and q in 1..n+1")
    return sum(value >= q for value in w[:p])


def rank_margin_matrix(u: Sequence[int], v: Sequence[int]) -> list[list[int]]:
    """Return NW margins R_u(p,q)-R_v(p,q), p,q=1,...,n-1."""
    u = validate_permutation(u)
    v = validate_permutation(v)
    if len(u) != len(v):
        raise ValueError("permutations must have the same size")
    n = len(u)
    counts_u = [0] * (n + 1)
    counts_v = [0] * (n + 1)
    matrix: list[list[int]] = []
    for p in range(1, n):
        counts_u[u[p - 1]] += 1
        counts_v[v[p - 1]] += 1
        ru = rv = 0
        row: list[int] = []
        for q in range(1, n):
            ru += counts_u[q]
            rv += counts_v[q]
            row.append(ru - rv)
        matrix.append(row)
    return matrix


def bruhat_rank(u: Sequence[int], v: Sequence[int]) -> BruhatCertificate:
    """Exact NW-rank test for u <= v, returning the first failing coordinate."""
    u = validate_permutation(u)
    v = validate_permutation(v)
    if len(u) != len(v):
        raise ValueError("permutations must have the same size")
    n = len(u)
    counts_u = [0] * (n + 1)
    counts_v = [0] * (n + 1)
    for p in range(1, n):
        counts_u[u[p - 1]] += 1
        counts_v[v[p - 1]] += 1
        ru = rv = 0
        for q in range(1, n):
            ru += counts_u[q]
            rv += counts_v[q]
            if ru < rv:
                return BruhatCertificate(False, p, q, ru, rv)
    return BruhatCertificate(True)


def bruhat_sorted_prefix(u: Sequence[int], v: Sequence[int]) -> BruhatCertificate:
    """Independent Gale/sorted-prefix test for u <= v.

    For each p, sort the first p entries increasingly.  The p-prefix of u must be
    componentwise <= the p-prefix of v.
    """
    u = validate_permutation(u)
    v = validate_permutation(v)
    if len(u) != len(v):
        raise ValueError("permutations must have the same size")
    n = len(u)
    for p in range(1, n):
        left = sorted(u[:p])
        right = sorted(v[:p])
        for index, (a, b) in enumerate(zip(left, right), start=1):
            if a > b:
                # Translate the sorted-prefix failure into an exact rank failure.
                q = b
                ru = sum(value <= q for value in u[:p])
                rv = sum(value <= q for value in v[:p])
                if not ru < rv:
                    # A robust fallback: scan all q to identify the equivalent rank witness.
                    for q2 in range(1, n):
                        ru2 = sum(value <= q2 for value in u[:p])
                        rv2 = sum(value <= q2 for value in v[:p])
                        if ru2 < rv2:
                            return BruhatCertificate(False, p, q2, ru2, rv2)
                    raise AssertionError(f"sorted-prefix failure at component {index} has no rank witness")
                return BruhatCertificate(False, p, q, ru, rv)
    return BruhatCertificate(True)


def inversion_count(w: Sequence[int]) -> int:
    w = validate_permutation(w)
    return sum(w[i] > w[j] for i in range(len(w)) for j in range(i + 1, len(w)))


def parse_permutation(text: str) -> Permutation:
    fields = text.replace(",", " ").split()
    if not fields:
        raise ValueError("empty permutation")
    return validate_permutation(tuple(int(field) for field in fields))


def format_permutation(w: Sequence[int]) -> str:
    return " ".join(str(x) for x in w)


def all_A(n: int) -> Iterator[Permutation]:
    """Simple reference generator; intended only for small n."""
    from itertools import permutations

    if n < 1:
        raise ValueError("n must be positive")
    t = n // 2
    for left in permutations(range(1, t + 1)):
        for right in permutations(range(t + 1, n + 1)):
            yield left + right


__all__ = [
    "BruhatCertificate",
    "Permutation",
    "all_A",
    "bruhat_rank",
    "bruhat_sorted_prefix",
    "f_direct",
    "f_parity_coordinates",
    "format_permutation",
    "in_A",
    "in_A_tilde",
    "in_B",
    "insert_max",
    "insertion_swap",
    "inversion_count",
    "northwest_rank",
    "parse_permutation",
    "rank_margin_matrix",
    "reverse_complement",
    "southwest_rank",
    "validate_permutation",
]
