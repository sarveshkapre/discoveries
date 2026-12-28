# A sharp bound for greedy sums of distinct-primorial products

[Antti Karttunen’s A328483](https://oeis.org/A328483) (October 19, 2019)
repeatedly subtracts the greatest element of [A129912](https://oeis.org/A129912)
that fits the current remainder. A coin in this system is a product of
distinct primorials, including the empty product 1. The greedy algorithm
may use a coin repeatedly.

**No coin occurs more than twice.** At four the expansion is $2+2$,
so the bound cannot be reduced. At zero we take the empty expansion
and maximum digit zero, as in the [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A328/A328483.seq).

## The covering argument

Index primes from zero, put $P_i=p_0\cdots p_i$ and set
$B_k=\prod_{i<k}P_i$. Thus $P_0=2$ and $B_0=1$. First observe that

$$p_{k+1}\le3B_k,\qquad P_k\le3B_k.$$

The first inequality starts with $p_1=3$. For the induction, Bertrand’s
postulate gives $p_{k+2}\le2p_{k+1}$, while $B_{k+1}=P_kB_k\ge2B_k$.
For the second inequality use $P_0=2$ and multiply the first inequality
by $P_k$ to get the next case.

**Claim.** For $0<n<3B_k$ some product $c$ of a subset of
$P_0,\ldots,P_{k-1}$ has $c\le n<3c$.

At $k=0$ the empty product works. When adding $P_k$, retain the previous
cover if $n<3B_k$. Otherwise $P_k\le3B_k\le n<3B_kP_k$, so the integer
quotient $\lfloor n/P_k\rfloor$ is positive and below $3B_k$. Apply the
previous cover to it, obtaining $b$. The new coin $bP_k$ uses distinct
indices and satisfies $bP_k\le n<3bP_k$.

Since $B_k>k$, taking $k=n$ covers every positive remainder. In particular
the greatest affordable coin $g$ satisfies $n<3g$. Even the entire
remaining sum cannot pay for three copies of $g$. Applying this at the
first use of each coin proves the result.

## Earlier work and scope

Bill McEachen supplied the underlying products in 2007. Karttunen’s
entry states the observed bound and gives numerical examples, including
$720=420+210+60+30$. The [related Left to Solve question](https://lefttosolve.com/p/oeis-a129912)
asks about distances from odd primes and does not assert this greedy law.
[Bertrand’s theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Bertrand.lean)
is imported from Mathlib.

Searches on December 28, 2026 for A328483, A129912, greedy sums,
products of distinct primorials and consecutive ratios covered OEIS,
GitHub, the web, Crossref and DataCite. No previous proof of the maximum
digit bound was located. Independent review and priority remain open.
Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the
argument, formalized it and prepared the checks and exposition.

## Replay

From this directory with elan and Python 3, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_greedy.py
```

In `GreedyPrimorial` the Lean 4.33.1 targets `cover` and `greatest` verify
coverage and the greedy selection, `sum_greedy` verifies the expansion,
and `multiplicity`, `maxDigit_le_two` and `sharp` prove the exact bound.
The audit reports only `propext`, `Classical.choice` and `Quot.sound`
and replays the module with `leanchecker`.

The independent program enumerates the product set and subtracts coins
one by one for every input through 30,030. Download [Karttunen’s table](https://oeis.org/A328483/b328483.txt)
and run `python3 check_greedy.py b328483.txt` to reproduce the comparison.
All 30,031 entries agreed, including the zero convention.

The original [pull request #196](https://github.com/sarveshkapre/discoveries/pull/196) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
