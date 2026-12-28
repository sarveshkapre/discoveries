# A mask always exposes the same digit

**A303849 and A303847 agree at every index.** They are permutations of the positive integers. The prime rule and the even rule always expose exactly the digit 2.

For example, both streams start

```text
1 20 2 21 3 22 4 23 5 24 6 25 7 26 8 27 9 28 200 10 201 11
```

The transition from 28 to 200 is instructive. The one-digit numbers are gone, so 28 itself must now serve as a mask. The next number has to be longer. Covering the last two digits of 200 leaves 2.

## Statement

Take any property $P$ of positive integers whose least accepted value is a single digit $d$. Start at 1 and take distinct positive integers. Adjacent terms have different lengths. Delete as many digits from the right of the longer number as the shorter number has. The remaining prefix must satisfy $P$.

The lexicographically first infinite stream exists. It depends only on $d$. Every adjacent pair exposes exactly $d$, and every positive $x$ occurs by **index $20x+1$** with the first term indexed by one.

## Proof

Consider a scale $b=10^e$. Short numbers lie in $[b,10b)$, so a short mask deletes the suffix modulo $10b$. Let $S$ be the set of used values. Keep the following conditions.

1. All positive numbers below $b$ have occurred.
2. The used values at least $10b$ form exactly the interval $[d(10b),d(10b)+j)$ for some $j\ge0$.
3. We have $2j\le |S|$. Either the last term is short and the inequality is strict, or the last term belongs to the long interval and a free short number remains.

Initially $b=1$, $S=\{1\}$ and $j=0$. The first two conditions give $|S|\le10b+j$, hence $j\le10b$.

**Short to long.** When the last number is short, the strict inequality gives $j<10b$. Take $y=d(10b)+j$. Its uncovered prefix is $d$. Every smaller legal long number has already occurred. No unused number is shorter than the last term, and equal lengths are forbidden.

If a free short number remains, increase $j$ by one. The old strict inequality implies $2(j+1)\le |S|+1$. Otherwise replace $b$ by $10b$ and set $j=0$. Every former long number, including $y$, now lies in the new short interval since $d\le9$. Nothing longer has been used.

**Long to short.** The smallest unused positive integer is short. The last number exposes $d$ against that mask since $j\le10b$. This is the smallest possible choice even before imposing the prefix condition. It increases $|S|$ by one without changing $j$, making the inequality strict.

These transitions preserve all conditions and continue forever. Each choice is the least locally admissible value and now has an infinite extension. This proves lexicographic minimality. The choices use only $d$, so every pair of rules with that minimum produces the same stream.

Finally $|S|\le10b+j\le20b$. After $20x+1$ terms we must have $b>x$, so $x$ has occurred.

## Checking the result

From this directory with Lean 4.33.1, pinned mathlib and Python 3.8 or later, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_masks.py
```

[The Lean development](A303849.lean) uses index zero for the initial 1. `DecimalMasks.advance` proves the two transitions, `admissible` and `earliest` give validity and lexicographic minimality, `covers` gives the index bound, and `same` and `exposed` establish the general rule. `mathar` and `solutions` specialize to primes and even numbers. The verifier prints the axioms and replays the module.

[The independent program](check_masks.py) tries every possible shorter length before scanning longer numbers. It compares 10,001 terms with the identical SHA-256 of the two original tables, [even](https://oeis.org/A303849/b303849.txt) and [prime](https://oeis.org/A303847/b303847.txt), and checks 90,000 transitions across nine more rules. These checks are separate from the proof.

## Sources and credit

Eric Angelini and Jean-Marc Falcoz introduced [A303849](https://oeis.org/A303849) and [A303847](https://oeis.org/A303847) on May 1, 2018. R. J. Mathar suggested equality after a finite comparison on June 23, 2018. See the source snapshots for [the conjecture](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A303/A303849.seq) and [the prime rule](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A303/A303847.seq). M. F. Hasler asked about the exposed digit 1 for [the square rule](https://oeis.org/A303848) in 2023. That case also follows from the theorem.

On December 28, 2026, searches by both IDs, the authors and the right-aligned mask condition found the numerical observations and no earlier proof of the proposed identity. Independent priority and statement review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and computational checks.
