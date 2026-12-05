# Growth of Havermann and Hanna’s reversed continued fractions

Read each prefix of positive digits backwards as a continued fraction. Among the streams whose fractions sum to one, the lexicographically least begins 2, 2, 10, 260. Hans Havermann and Paul D. Hanna introduced [OEIS A081088](https://oeis.org/A081088) in 2003 and gave its product formula and limiting logarithm ratio. This package derives the least stream, successive divisibility and the limit 1 + √2 from the definition. [Claim record](../../catalog/records/oeis-a081088-growth.md)

[Greedy.lean](Greedy.lean) proves the exact remaining sum, existence and uniqueness of the least stream, and divisibility. [Growth.lean](Growth.lean) proves the logarithm ratio for every stream satisfying that minimality condition. Lean index zero denotes OEIS index one.

The [archived OEIS entry](https://github.com/oeis/oeisdata/blob/b63689671b41a856122f90d253ebe0eb269403e4/seq/A081/A081088.seq) prints the eighth term correctly and describes it as 79 digits long. Its length is 83. Lean checks the integer bounds for 83 digits at index eight and 199 at index nine.

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Replay results](verification.txt)

## Reproduce the result

Install the version in the toolchain file. The manifest pins Mathlib and its dependencies. Run these commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v Greedy
lake env leanchecker -v Growth
python3 -IB verify.py
```

The [independent checker](verify.py) compares exact rational partial sums with the budget left after each prefix. It checks the smallest admissible next digit through term sixteen and compares the first eight digits with the published sequence. The limiting claim follows from the proof.

Sarvesh Kapre directed this work in a personal capacity. OpenAI Codex and ChatGPT assisted with the proofs, formalization, computation and writing. The related [OEIS A081090](https://oeis.org/A081090) records the denominator recurrence. Both original OEIS entries credit Havermann and Hanna.
