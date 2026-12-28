# The greedy integer-mean sequence never has a negative partial sum

In [A293835](https://oeis.org/A293835), Enrique Navarrete starts with 1. Each later term is the integer of least unused absolute value making the new arithmetic mean integral. An absolute value is used at most once, zero is allowed, and a positive sign wins a tie. Navarrete conjectured nonnegativity of the [partial sums A293836](https://oeis.org/A293836) on October 16, 2017.

**Every partial sum is nonnegative.** Its positive-index zeros are precisely 6, 7 and the sequence beginning at 16 and iterating $t\mapsto3t+1$. This last list coincides with [A052909](https://oeis.org/A052909) from index 2. The recurrence there describes generating-function coefficients. Here it follows from a restart in the greedy algorithm.

## Why the rule restarts

Say length $t$ is a restart if the sum is zero and the magnitudes used are exactly $0,\ldots,t-1$. Directly applying the rule gives

$$1,3,2,6,-7,-5,0,8,10,12,14,4,-9,-11,-13,-15.$$

The sums vanish at 6, 7 and 16 and are positive elsewhere in this prefix. Length 16 is a restart. At any positive restart $t$ the next $2t+1$ terms are

$$t+1,t+3,\ldots,3t-1,\quad t,\quad -(t+2),-(t+4),\ldots,-3t.$$

To prove the block, suppose the new length will be $N$ and the old mean is $m$. The new term must be congruent to $m$ modulo $N$, because the old sum is $(N-1)m$.

* **Rising part.** After $r<t$ rising choices the mean is $r$ and $N=t+r+1$. The candidate $r$ is used. The negative candidate $r-N=-(t+1)$ ties $N+r$ in magnitude at the first step, when the positive sign wins. Thereafter magnitude $t+1$ is used. The next negative candidate has magnitude $2N-r>N+r$. Thus $N+r=t+2r+1$ wins and raises the mean to $r+1$.
* **Middle.** Now $N=2t+1$ and the mean is $t$. The magnitude $t$ is still free and every smaller one is taken. Choosing $t$ leaves the mean unchanged.
* **Falling part.** After $r<t$ falling choices the mean is $t-r$ and $N=2t+2+r$. The magnitude $t-r$ is spent. The candidate $t-r-N=-(t+2r+2)$ is free and smaller in magnitude than the next positive candidate $t-r+N=3t+2$. It lowers the mean by one.

The [means A293837](https://oeis.org/A293837) therefore rise from zero to $t$, repeat $t$ and fall to zero. Exactly the magnitudes from $t$ to $3t$ have been added. Length $3t+1$ is another restart, with no intervening zero. Induction covers every length.

## Verification

```sh
lake exe cache get
sh reproduce.sh
python3 check_means.py
```

[Lean](A293836.lean) defines the greedy search by minimum rank and proves a legal choice always exists. In namespace `GreedyMeans`, `precedes` and `greedy` check the preference rule. A kernel-evaluated certificate verifies all prior candidates at each of the first 15 choices after the prescribed 1. Theorems `block` and `restart` prove the general step, `partial_sums` checks the literal sum and `zeros` includes the empty sum at index zero. Kernel replay uses only standard axioms.

The Python check independently scans magnitudes through length 1500 and merges two residue progressions through 108256. It also checks the SHA-256 of the comma-joined second column of [Navarrete’s table](https://oeis.org/A293835/b293835.txt).

[Definition snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A293/A293835.seq) · [Question snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A293/A293836.seq). David A. Corneth explicitly noted the candidate order in November 2017. Searches for A293835–7, the signed greedy mean, its initial values and the return indices found no earlier proof of this block law or nonnegativity. Historical priority and independent review remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
