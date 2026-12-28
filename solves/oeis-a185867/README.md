# All single-digit multiples preserving the original digits

Paul Richards's [A185867](https://oeis.org/A185867) consists of positive
integers $m$ whose decimal digits occur in order in $km$ for some integer
$2\le k\le9$. On 8 February 2011 Charles R. Greathouse IV asked if the
terms not divisible by 10 are finite, suggesting that the last is
$a(72)=7875$. See the [source record](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A185/A185867.seq).

**Yes. There are exactly 37 such terms.** Every term of A185867 is
uniquely $10^p s$ with $p\ge0$ and $s$ in this list.

```text
2    4    5    6    8    15   18   25   35   45   75
125  175  225  275  375  475  575  625  675  875
1125 1375 1625 1875 2375 2625 2875 3375 3625 3875
4625 4875 5625 5875 6875 7875
```

For example, $9\cdot7875=70875$ inserts a single zero. There are 72 terms
up to and including 7875.

## The insertion equation

Removing a common trailing zero from two strings preserves the subsequence
test in both directions. A match ending earlier can always move its final
matched zero to the final position. It therefore suffices to classify
$m$ with $10\nmid m$.

Since $m<km<10m$, the product has at most one extra digit. Equality of
lengths would force equal strings. Thus exactly one digit $d$ was inserted,
possibly at the front. Put $T=10^p$ where $p$ counts the digits after the
insertion. The unchanged suffix $c$ may start with zeros. With prefix $a$
we have

$$
m=c+Ta,\qquad km=c+T(d+10a),\qquad 0\le c<T.
$$

Subtracting gives $(k-1)m=T(9a+d)$. If $p\ge4$, then
$10000\mid(k-1)m$. Since $1\le k-1\le8$, this forces $10\mid m$.
Indeed the multiplier can supply at most three factors of 2 and at most
one factor of 5. Hence $p\le3$.

Rearrange once more to get

$$
(k-1)c=Tr,\qquad r=(10-k)a+d.
$$

It follows that $0\le a\le r<k-1\le8$. This leaves just eight multipliers,
four possible suffix lengths and at most eight choices each for $a$ and
$r$. When $(k-1)\mid Tr$, the candidate is $m=Tr/(k-1)+Ta$.
The Lean certificate checks that every such candidate satisfying the
bounds and $10\nmid m$ belongs to the displayed list. In the other
direction, each listed number is checked directly against the decimal
subsequence definition with a witnessing multiplier.

Restoring trailing zeros gives every term. The representation is unique
since none of the 37 numbers has a trailing zero. For the rank check only
exponents 0 through 3 can contribute a term at most 7875.

## Verification and attribution

Run from this directory with the pinned toolchain and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_digits.py
```

[Lean](A185867.lean) defines `DecimalInsertion.Good` using the actual
most-significant-first digits and `List.Sublist`. Theorems `split_digits`
and `trailing_zero` justify both reductions. `seed_iff`, `classify`, `last`,
`exceptional_count` and `position` establish the classification, maximum
and rank. The arithmetic certificate and witnesses use kernel reduction.
The separate Python check scans all 150,000 positive integers up to its
bound by matching digit strings and recovers exactly the 115 predicted hits.

Richards introduced the sequence on 5 February 2011. Greathouse supplied
the question, prediction and [membership program](https://github.com/gfis/OEIS-prog/blob/fb375daf77829667fb7d46a43f3856dbfc5e8702/prog/gp/a185/A185867.gp).
[Erich Friedman's July 2019 problem 2](https://erich-friedman.github.io/mathmagic/0719.html)
studies related substitutions and observes that trailing zeros preserve
examples. Its tables give selected smallest pairs for substitutions.
No prior complete classification of A185867 was located on 28 December 2026.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof,
formalization and checks. Independent review pending.
