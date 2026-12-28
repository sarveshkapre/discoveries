# Fibonacci records in the iterated ordinal transform

Rémy Sigrist's [A327616](https://oeis.org/A327616), dated 6 July 2020,
lists five observations. Four hold as printed. The first-occurrence formula
needs an offset correction. Write $F_0=0$, $F_1=1$.

* Row $r\ge1$ has **every** value from 1 through $F_r$ and no others.
* The positions of 1 are position 1 and the positive members of
  [A060138](https://oeis.org/A060138).
* For $m\ge1$ the first position of $m$ is **A048297$(m-1)$**.
  [A048297](https://oeis.org/A048297) starts at index 0.
  The printed $m+1$ fails already at $m=1$, since A048297$(2)=7$ and $a(7)=3$.
* For $k\ge0$, $a(4^k)=F_{2k+1}$ and $a(2\cdot4^k-1)=F_{2k+2}$.

In the [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A327/A327616.seq) the recursion is
phrased for $n>1$, leaving row 2 unspecified. We take row 2 to be $[1]$,
as in Sigrist's table and the same rule at $n=1$. Positions in the table
are one-based. In Lean `entry i` denotes $a(i+1)$.

## Two prefix statistics

Let $T$ replace each letter by its running occurrence count.
Set $P_0=[1]$ and $P_{n+1}=P_n\,T(P_n)$ by concatenation.
Then $P_n$ has length $2^n$. For a prefix $U$ let $H(U)$ be the
number of distinct letters and $O(U)$ the number of ones.

For each $j>0$, the number of occurrences of $j$ in $T(U)$ is exactly
the number of letters that occur at least $j$ times in $U$.
In particular $O(T(U))=H(U)$, and 1 is a most frequent letter of $T(U)$.
This also holds for every prefix of the full sequence. Each prefix
consists of the initial 1, whole transformed rows and possibly a transformed
prefix, and the inequalities on letter counts add.

It follows that $T(U)$ has support $[1,O(U)]$. Every prefix also has initial
interval support, since it is a concatenation of such pieces. Starting with
$(H,O)=(1,1)$ on $P_0$, the update on complete prefixes is
$(H,O)\mapsto(\max(H,O),O+H)$. Thus $H(P_n)=F_{n+1}$ and $O(P_n)=F_{n+2}$,
which proves the row assertion.

## The addresses of records

Use zero-based addresses $i=p-1$. For $0\le t\le2^n$ write $H_n(t)$
and $O_n(t)$ for the two statistics on the first $t$ terms of $P_n$.
Monotonicity of the supports gives

$$
H_{n+1}(2^n+t)=\max(F_{n+1},O_n(t)),\qquad
O_{n+1}(2^n+t)=F_{n+2}+H_n(t).
$$

An increase in $H$ is precisely a first occurrence. In $P_{n+2}$ the
first half repeats $P_{n+1}$. The third quarter gives no increase because
$O_n(t)\le F_{n+2}$. In the final quarter,

$$
H_{n+2}(3\cdot2^n+t)=F_{n+2}+H_n(t).
$$

Consequently the binary addresses of first occurrences, padded to the
length of the level, consist exactly of blocks 0 and 11. At length zero the
empty word works, and at length one only 0 works. The second equation
shows that a 1 at a nonzero address has a leading 1 followed by just such
blocks. The all-zero address also holds a 1.

Appending 0 or 11 to the address sends the **position** $p$ to $2p-1$
or $4p$. Starting at position 2 gives Kimberling's positive A060138.
Starting at 1 gives the set in Henry Bottomley's description of A048297.
Because the supports are initial intervals, new values arrive in order.
The Fibonacci bounds show that every positive value does arrive.

Finally, the largest admissible $n$-bit record address is all ones if
$n$ is even, and all ones followed by a final zero if $n$ is odd.
Thus the last new value of $P_n$ occurs at $2^n$ or $2^n-1$ respectively.
It is $F_{n+1}$, giving both boundary identities.

## Checking the continued-fraction interpretation

The Lean statement `AtIndex j i` uses the increasing order of the generated
positions, with zero-based rank $j$ and address $i$. Here is a separate
derivation that this is the coefficient convention of A048297.
Put $t=1/X$. Let $G$ sum $t^i$ over the record addresses in characteristic
two. By removing the last block we get $G=G(t^2)+t^3G(t^4)=G^2+t^3G^4$.
The even branch includes zero once. The odd branch ends in 11 and is disjoint.
Since $G(0)=1$, division by $G$ gives $1=G+t^3G^3$.
Thus $B=tG$ satisfies

$$
B=\frac{t}{1+t B(t^2)}.
$$

This determines each coefficient from earlier ones and is exactly the
continued fraction $[0;X,X^2,X^4,\ldots]$ by removing its first level.
This last power-series identification is a written argument.

## Verification and credit

Run in this directory with the pinned Lean toolchain and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_rows.py
```

[Lean](A327616.lean) proves `row_support`, `ones_positions`,
`first_occurrence` with `exists_index`, `fourth_power`, `twice_fourth` and
`index_correction` in `OrdinalRows` from the running-count definition.
The Python program compares the first 8,192 terms with
[Sigrist's table](https://oeis.org/A327616/b327616.txt) by digest.
It generates 65,536 entries and checks all 1,597 first positions against
the continued fraction computed over the two-element field.

Sigrist supplied the predictions and data. Jeffrey Shallit recorded A048297,
Henry Bottomley gave its position rule in 2000, and T. D. Noe noted the
equivalent fibbinary formula in 2006. Clark Kimberling introduced the related
self-generating set in [2000](https://cs.uwaterloo.ca/journals/JIS/VOL3/goldentext.html).
The [SPL examples](https://github.com/rd--/spl/blob/308eb3dbf1e77002441fb4b3157967c02ba2b32e/Help/Reference/ordinalTransform.help.sl)
illustrate the transform. No prior proof of the five links to A327616 was
located on 28 December 2026.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof,
formalization and checks. Independent review pending.
