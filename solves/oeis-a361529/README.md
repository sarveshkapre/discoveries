# Exact periods for noncrossing partitions with distinct block sizes

[Peter Kildeager, March 14, 2023](https://oeis.org/A361529) proposed
periods 4 modulo 2 and 18 modulo 3 for the number $a(n)$ of noncrossing
partitions of an $n$-set with distinct block sizes. **Both are least
positive periods**, starting at $n=0$. The empty partition contributes
$a(0)=1$. The [snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A361/A361529.seq)
includes Kildeager's January 2024 correction to the terms.

## From noncrossing partitions to size profiles

Write $D_k(n)$ for the number of strictly increasing lists of $k$
positive sizes summing to $n$. For $n>0$, Kreweras's
[Theorem 4 (1972)](https://doi.org/10.1016/0012-365X(72)90041-6),
also stated as [equation (5) here](https://dmtcs.episciences.org/articles/2813/download#page=3),
counts noncrossing partitions with $b_j$ blocks of size $j$ and
$k=\sum b_j$ by $n!/((n+1-k)!\prod_j b_j!)$. Here $b_j\in\{0,1\}$.
Each profile therefore has the same weight for a fixed $k$.

One way to see this specialization is to decompose at the block
containing the first point. A block of size $j$ leaves $j$ ordered
intervals, including the one after its last point. No other block can
meet two of these intervals without creating a crossing. Conversely,
any choice of noncrossing partitions of the intervals reconstructs
the partition uniquely. The corresponding ordered tree has one
vertex of outdegree $j$ for that block, and a leaf for each empty
interval. There are $n+1$ vertices. A preorder outdegree word has
the $k$ distinct positive sizes once each and $n+1-k$ zeros.

Subtract one from each entry. Among the $n+1$ cyclic starting
positions, exactly one makes all proper partial sums nonnegative.
It starts just after the first minimum of the partial sums including
the final sum $-1$, with wraparound. Indeed, a valid start after
position $i$ requires the later sums to be at least the sum at $i$
and the earlier sums to be strictly larger. Such a word reconstructs
a unique tree by filling the next available child slot at each step.
The total $-1$ rules out a smaller rotation orbit. Dividing the
multinomial word count by $n+1$ gives the claimed weight.

With $(n)_j$ the falling factorial, we get, also for $n=0$,

$$a(n)=1+\sum_{k\ge2}(n)_{k-1}D_k(n).$$

The 1 counts the single block, or the empty partition at zero. Terms
with $k>n$ vanish. For $k\ge4$ the weight contains three consecutive
factors, so

$$a(n)\equiv 1+nD_2(n)+n(n-1)D_3(n)\pmod 6.$$

## The two remaining sizes

Subtract 1 from every part of a strict profile. Either all parts stay
positive or the first part becomes zero and is removed. The inverse
operations are disjoint. Hence
$D_k(n+k)=D_k(n)+D_{k-1}(n)$ for $k\ge1$.

In particular $D_2(n+2)=D_2(n)+1$ for $n\ge1$. Modulo 2 the
three-part term vanishes, and shifting by 4 adds two to $D_2$.
Modulo 3, $D_2$ repeats after six positions. Moreover

$$D_3(n+6)-D_3(n)=D_2(n)+D_2(n+3).$$

For $n\ge1$ this increment repeats modulo 3 every six positions.
Adding three successive increments proves the 18-step congruence.
The coefficients of $D_2$ and $D_3$ vanish at zero and at the
corresponding shifted index modulo the relevant modulus.

To rule out shorter periods, modulo 2 use the zero at index 3 and
the three following nonzero entries. Modulo 3, both indices 11
and 14 are zeros. No shift from 1 through 17 preserves both zeros.
These finite comparisons are checked in Lean using the recurrences.

## Verification and scope

[A361529.lean](A361529.lean) uses Kreweras's specialized sum as the
definition `DistinctBlocks.a`. The classical correspondence to geometric
noncrossing partitions is supplied above in writing. `mem_profiles`
identifies the generated lists with all strict positive size profiles.
`least_two` and `least_three` prove the period and minimality statements
for the sum, with no unproved hypotheses or imported enumeration axiom.

```sh
lake exe cache get
sh reproduce.sh
python3 check_intervals.py
```

Run in this directory. The three targets replayed with `propext`,
`Classical.choice` and `Quot.sound`. The Python check uses the interval
decomposition directly, tracking used sizes by a bit mask. It reproduced
all 37 values in the snapshot. It does not use the factorial weights.

Kildeager supplied the conjectures and terms. The fixed-size enumeration
is classical and also appears in [A306438](https://oeis.org/A306438).
A later comparison on December 28, 2026 supersedes the original search conclusion. The Prizmic collection established the two minimal periods using the Kreweras enumeration.

[Earlier period proof](https://github.com/markprizmic1-source/oeis-conjecture-proofs/commit/63c4f4632be3ff3273ae143bce9baff20bb72628)

Historical priority and independent review remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed and checked the period
argument and wrote the formalization, exposition and enumeration.

The original [pull request #176](https://github.com/sarveshkapre/discoveries/pull/176) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
