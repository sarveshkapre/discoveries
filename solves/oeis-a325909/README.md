# Alternating partial sums determine a greedy sequence in triples

Rémy Sigrist’s [A325909](https://oeis.org/A325909), dated September 8, 2019, asks for the lexicographically earliest sequence of distinct positive integers for which $n$ divides $S_n=\sum_{i=1}^n(-1)^i a(i)$ for every $n\ge1$. The [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A325/A325909.seq) proposes a formula without a proof of minimality.

**The proposed triples are correct.** For every $j\ge0$,

$$(a(3j+1),a(3j+2),a(3j+3))=(3j+1,6j+3,3j+2).$$

The omitted positive integers are exactly the multiples of six.

## Proof

Let $h_n=0$ if $3\mid n$ and $h_n=n$ otherwise, including $h_0=0$. The proposed term at $n$ is $h_{n-1}+h_n$. Cancellation gives $S_n=(-1)^n h_n$. The three columns of the triples increase and lie respectively in the classes 1, 0 and 2 modulo three. Thus the terms are distinct and meet every divisibility condition. The middle column consists of all odd multiples of three, proving the assertion about omissions.

Suppose a competing sequence agrees up to $n-1$. A possible next value $z$ must satisfy $z\equiv h_{n-1}\pmod n$.

* At $n=3j+1$ the first positive possibility is $n$.
* At $n=3j+2$ the first is $n-1$, already used at the previous step. The next is $2n-1=6j+3$.
* At $n=3j+3$ the first is $n-1=3j+2$.

Each lower bound is attained by the admissible infinite sequence above. This rules out a smaller competitor at its first disagreement, proving global lexicographic minimality.

## Prior work and verification

Sigrist supplied the formulas, signed examples and a direct PARI search. [LODA](https://github.com/loda-lang/loda-programs/blob/25f6ffdc8b90488f0ead10feeeff2d1788e219ef/oeis/325/A325909.asm) generates terms. The [ATP benchmark](https://github.com/ai4reason/oeis-atp-benchmark/blob/4a80a91728dffea1407ee2f0b8f55622761935cc/pb/A325909.smt2) compares synthesized programs, and [Sequencelib](https://github.com/provables/sequencelib/blob/dfb06c18bba196b5aa5bcb3725fe9d201fb9a61a/Sequencelib/Synthetic/A325/A325909.lean) gives a Lean definition from synthesis. Those are useful comparisons for the numerical sequence. The proof here starts from the signed divisibility and distinctness conditions, with an explicit quantifier over competing infinite sequences. No implementation was imported. Searches for A325909, its initial terms, Sigrist and alternating divisibility found no previous proof of this minimality claim. Historical priority and independent review remain open.

```sh
lake exe cache get
sh reproduce.sh
python3 check_greedy.py
```

[Lean](A325909.lean) ignores index zero. In namespace `AlternatingGreedy`, `alternating_sum` computes the literal signed sum, `earliest` proves admissibility and minimality, `unique` proves agreement at all positive indices and `image` computes the exact range. Kernel replay reports only standard axioms. The separate Python check tries candidates from 1 up at each of 3000 steps and matches the digest of all 66 comma-joined source terms.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
