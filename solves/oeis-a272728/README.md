# Record heights in a reversal sequence

Ivan Neretin defined [A272727](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A272/A272727.seq) by starting with $x_0=0$ and letting $x_n$ count coincidences between the preceding $n$ terms and their reversal. For $n\ge1$ put $a_n=x_{2n-1}-n$, his [A272728](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A272/A272728.seq).

Danny Rorabaugh observed on May 12, 2016 that the first occurrence of $k-1$ is at $2^k-k$ for every positive $k$. We prove this and the whole following descent.

$$
\min\{n\ge1:a_n=k-1\}=2^k-k,\qquad
a_{2^k-k+j}=k-1-j\quad(0\le j<k).
$$

For example, the first height 3 occurs at index 12, followed by 2, 1 and 0.

## Proof by reflecting the matching indices

Exactly the even indices of $x$ are zero. Indeed, an odd-length prefix has a central coincidence. In an even-length prefix each reflected pair has opposite parity, so by induction only one of its entries is zero.

Write $b_m=x_{2m+1}$ and define

$$
M_m=\{0\le i<m:b_i=b_{m-1-i}\},\qquad h_m=|M_m|.
$$

The $m+1$ even positions match in the prefix of length $2m+1$. The remaining matches give $b_m=m+1+h_m$ and $a_{m+1}=h_m$.

Let $p_0=0$ and $p_{k+1}=2p_k+k+1$. We show inductively that $h_m\ge k$ implies $m\ge p_k$, and $h_{p_k+j}=k-j$ for $0\le j\le k$. Both statements hold at $k=0$.

**Lower bound.** If $h_m\ge k+1$, let $i=\min M_m$. Reflection keeps $M_m$ inside $[i,m-1-i]$, so $m\ge2i+k+1$. The match at $i$ gives

$$
i+1+h_i=b_i=b_{m-1-i}\ge m-i.
$$

Hence $h_i\ge k$, so $i\ge p_k$ and $m\ge p_{k+1}$.

**Attainment and descent.** Set $p=p_k$. On $[p,p+k]$ the induction hypothesis gives $b_i=p+k+1$. Before $p$ we have $h_i<k$, and after $p+k$ we have $b_i\ge i+1>p+k+1$. Thus each value through index $p+k$ is strictly smaller than every later value.

For $m=2p+k+1+j$ with $0\le j\le k+1$, the match set is exactly $[p+j,p+k]$ in integer indices. Inside it, both indices of a reflected pair lie on the constant interval. Outside it, one lies at or before $p+k$ and the other lies after it. This gives $h_m=k+1-j$ and closes the induction.

Finally $p_k+k+2=2^{k+1}$ by the recursion. Returning to one-based indexing yields the stated formulas.

## Verification

Run from this directory with elan and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_prefix.py
```

[The Lean file](A272728.lean) defines the reversal count recursively and takes the final difference in the integers. `ReversalHeights.first_occurrence` is an `IsLeast` statement with the source offset. `ReversalHeights.descent` covers the full descending interval. The script compiles with Lean 4.33.1 and [pinned Mathlib](lakefile.toml), prints the axioms and replays the module with `leanchecker`. Both reports list only `propext`, `Classical.choice` and `Quot.sound`. [The prefix check](check_prefix.py) constructs the sequence by direct reversal through $a_{2047}$ and checks the first eleven records.

## Related work and credit

Neretin introduced the sequences. Rorabaugh proposed the first-occurrence formula. [A272729](https://oeis.org/A272729) concerns multiplicities in the original reversal sequence. The [previous proof by frido22, ported by rodolfoquint](https://github.com/lefttosolve2/open-math-agents/pull/28958) describes those fibres and their connection to [A037988](https://oeis.org/A037988). That proof and its underlying statement informed the source comparison. Here the target is the first occurrence in the **difference** sequence. The argument derives it directly from the first matching index and uses no phutball theorem. A later comparison on December 28, 2026 supersedes the original search conclusion. The first-appearance assertion for the multiplicities in A272729, together with the unit steps and zero valleys in A272728, gives the same first-height law. The independent argument from prefix reversal remains useful. Historical priority of the index formula is uncertain.

Write $b_i=A272727(2i-1)$ and $h_i=b_i-i$ for $i\ge1$. The recorded unit steps of $h$ mean $b$ increases by zero or two. Its first term is 1 and it is unbounded. A run of $r\ge2$ copies of $2t-1$ is a descent of $r-1$ steps of $h$. At its end the next step ascends, so that end is a local minimum. The recorded zero-valley property makes its last index $2t-1$. Thus the run starts at $2t-r$ with height $r-1$.

The multiplicity $r$ at rank $t$ is A272729. That entry states that $k$ first occurs at $2^{k-1}$. No larger multiplicity occurs earlier, since the same assertion applies to each larger value. Every earlier peak ends in a shorter descent. Consequently the first occurrence of height $k-1$ is at $2^k-k$ and the next $k-1$ terms descend to zero. The case $k=1$ is the initial value.

[Multiplicity entry](https://oeis.org/A272729)

Independent priority and statement review are pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex selected the question, developed the reflection argument, wrote the Lean and Python code and ran the checks. This package contains original proof code. The linked OEIS, Left to Solve and Mathlib resources retain their respective licenses.

The original [pull request #159](https://github.com/sarveshkapre/discoveries/pull/159) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
