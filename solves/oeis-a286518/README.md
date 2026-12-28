# How many divisor sets are connected?

For $n>1$ consider finite sets of divisors greater than one whose least common multiple is $n$. Write

- $C(n)$ for the number whose graph, with edges between distinct members sharing a factor greater than 1, is connected ([A286518](https://oeis.org/A286518)).
- $B(n)$ for the number whose elements sum to at most $n$ ([A318670](https://oeis.org/A318670)).

**Antti Karttunen’s conjecture holds.** We have $C(n)\ge B(n)$, with equality precisely for primes.

For composite $n$ the best possible constant is surprisingly close to two. The sharp result is

$$
\frac{C(n)}{B(n)}\ \ge\ \frac{1\,073\,578\,368}{536\,789\,597}
=1.9999984612\ldots
$$

Equality holds exactly for products of five distinct primes for which the sum of the divisors strictly between 1 and $n$ is at most $n$. At $n=323323$ the two counts are $2\,147\,156\,736$ and $1\,073\,579\,194$. Doubling the second overshoots the first by 1,652.

## Short proof of the conjecture

Adjoin $n$ to each set counted by $B$. The new vertex is adjacent to all other vertices, and the least common multiple stays $n$. The only input already containing $n$ is $\{n\}$. Its image is a singleton, and on every other image we recover the input by deleting $n$.

At a composite $n$ take $1<d<n$ with $d\mid n$. The connected set $\{d,n\}$ is missed. The singleton $\{d\}$ has the wrong least common multiple and the pair exceeds the budget. At a prime the singleton $\{n\}$ is the only possibility.

This proves the OEIS claim and the equality criterion, independently of the sharp bound below.

## A count by layers

Write $t=\tau(n)$ and $S=2^{t-2}$. Let $T$ count the subsets of divisors strictly between 1 and $n$ whose least common multiple falls short of $n$. Include the empty subset in $T$. Let $A$ count all sets with the required least common multiple and $D$ count disconnected ones. Then

$$
A=2S-T,\qquad C=2S-T-D\ge S,\qquad B\le B_*:=S-T+1.
$$

Indeed there are $S$ sets containing the top divisor, all connected. Of these only the singleton has acceptable sum. There are $S-T$ eligible sets in the other layer before imposing the sum restriction.

## At least 56 divisors

Let $m=\lfloor t/2\rfloor$. In a disconnected set no prime can divide members of two different components. Every prime of $n$ occurs. Grouping the components into two nonempty classes gives an unordered bipartition of the primes of $n$. With $k$ distinct primes, there are $2^{k-1}-1\le m-1$ such bipartitions.

Fix one bipartition. The products of the full prime powers on the two sides have divisor counts $a,b\ge2$ with $ab=t$. Each member must lie entirely on one side. There are at most $a+b-2$ possible members, and $(a-2)(b-2)\ge0$ gives $a+b-2\le m$. Allowing all subsets gives

$$D\le (m-1)2^m.$$

Set $u=1\,073\,578\,368$ and $v=536\,789\,597$, so $2v-u=826$. For $m\ge28$,

$$2vm<826\cdot2^{m-2}.$$

Check $m=28$ and note that the right side doubles while the left side grows by a smaller factor. Hence $2v(D+1)<826S$. If $vC\le uB$, then $S\le C<2B$. But $T\ge1$ gives $2B-C\le D+1$, forcing

$$826B\le v(2B-C)\le v(D+1)<826S/2.$$

This is impossible.

## The 155 remaining composite signatures

The upper bound $B_*$ and the counts $A,C$ depend only on the prime exponent list $e=(e_1,\ldots,e_k)$. Write $\tau(e)=\prod_i(e_i+1)$. Enumerate nondecreasing integer factors $e_i+1\ge2$ with product at most 55. At each step try every factor from the previous one through the remaining budget, then divide the budget by that factor rounding down. Every nonempty prefix represents a signature. Exclude the single prime.

Inclusion-exclusion on the missed prime powers gives

$$A(e)=\sum_{J\subseteq[k]}(-1)^{|J|}2^{\tau(e-\mathbf1_J)-1}.$$

Use the recurrence recorded by Vladeta Jovovic. The component containing the first prime has a unique prime support $I$, so

$$
C(e)=A(e)-\sum_{1\in I\subsetneq[k]} C(e_I)A(e_{I^c}).
$$

The [finite check](check_signatures.py) compares $vC$ with $uB_*$ by integer arithmetic. The only ratios $C/B_*$ at or below two are

| Exponents | $C$ | $B_*$ |
| --- | ---: | ---: |
| $(2)$ | 2 | 1 |
| $(1,1)$ | 4 | 2 |
| $(1,1,1,1,1)$ | 2,147,156,736 | 1,073,579,194 |

The program also recomputes $A$ by grouping all subsets by their actual least common multiple. It independently recomputes $C$ by summing $\prod_{I\in\pi}A(e_I)$ over set partitions $\pi$, weighted by $(-1)^{|\pi|-1}(|\pi|-1)!$. Indeed a set with $h$ components contributes once per partition of those components. The total weight is the coefficient of $x$ in $x^h$ by the falling-factorial expansion.

For five distinct primes the full set of proper divisors greater than one has least common multiple $n$. Thus $B=B_*$ exactly when that full set fits the budget. The product $7\cdot11\cdot13\cdot17\cdot19=323323$ works since $8\cdot12\cdot14\cdot18\cdot20=483840$ is the sum of all its divisors. This proves attainment.

## Reproduction and scope

From this directory with Lean 4.33.1, pinned mathlib and Python 3.9 or later, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_signatures.py
```

[Lean](A286518.lean) encodes the two sets of subsets directly, using reflexive transitive closure for paths. `ConnectedDivisors.karttunen` and `equality` establish the full original claim and its equality cases through the two-layer count. `large` checks the large-case arithmetic given the bipartition bound. The bipartition argument, signature recurrences and attainment are written, and the 155-case check is in Python. The sharp strengthening is computer-assisted.

The script also regenerates all 10,000 values in [Jovovic’s table](https://oeis.org/A286518/b286518.txt) and all 1,259 in [Karttunen’s table](https://oeis.org/A318670/b318670.txt). It hashes the data lines with single spaces and a final newline, using the common convention at 1. For the second table it computes subset sums by dynamic programming.

## Prior work and credit

Gus Wiseman introduced A286518 in 2017. Antti Karttunen and David A. Corneth introduced A318670 in 2018. Karttunen proposed the comparison on February 17, 2024. Jovovic recorded the component recurrence on November 15, 2026. See the [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A286/A286518.seq), [starter sets](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A318/A318670.seq) and [A069626](https://oeis.org/A069626) for the unrestricted count. Searches by these entries, contributors, connected divisor sets and the comparison on December 28, 2026 found no earlier proof of the conjecture or sharp constant. Independent review remains open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and computations.
