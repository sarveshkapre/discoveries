# Fluctuations of the largest common subtree of two uniform attachment trees

Sarvesh Kapre · Author preprint · 27 December 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Examples](example.py) · [Lean proof](Variation.lean) · [BibTeX](citation.bib) · [alphaXiv](https://www.alphaxiv.org/abs/2612.uniform-attachment-tree-fluctuations)

Two trees grow independently. Each new vertex chooses its parent uniformly from the older vertices. How much of the two trees can we match? A matched edge must be an edge on both sides. We may forget the birth labels and reorder the branches.

On three vertices, the trees always look alike if we forget their roots. With the roots marked, a path starting at an end and the same path starting at its centre share only one edge. Their rooted score is two and their free score is three.

**Does the randomness wash out when we let the roots move?** [Bäumler and coauthors, page 7](https://arxiv.org/pdf/2609.30098v1#page=7) ask whether the free score divided by its mean tends to a constant or has a nontrivial limit law. We rule out the constant. Whether the whole sequence converges in distribution remains open here.

## Why a constant is impossible

Write $R_n$ for the rooted score, $X_n$ for the free score, and $r_n,x_n$ for their respective means. Picture both roots with $k$ branches of size at least $s$, in trees of size about $ks$. For any fixed $k$, this happens with a probability bounded below as $s$ grows. Pair the branches without looking inside. The expected return is at least $k r_s$.

The proof finds scales where even a player free to start anywhere averages at most $C k^a r_s$, with $a<1$ and $C$ independent of $k$. A second moment bound shows that half the expected return can be earned with positive probability. That leaves the factor $k^{1-a}/(2C)$. We can make it as large as we like by choosing $k$ first.

The probability can be tiny. What matters is that it stays above the same positive number throughout a set of geometric intervals of lower density as close to one as desired. The set and the probability bound can depend on the chosen factor.

## Where to read next

| Question | Finding | Evidence |
| --- | --- | --- |
| Can either score divided by its mean converge to a constant? | No, even the rooted score can exceed any fixed multiple of the free mean. | Sections 2–5 and [Lean](Variation.lean) |
| Do the two scores have the same growth exponent? | Yes. For all real $p,q$, the logarithm of the mean of $R_n^p X_n^q$, divided by $\log n$, tends to $\gamma(p+q)$. | Sections 3, 4, 11, 13 and [Lean](Variation/MomentLimit.lean) |
| How much can it help to move the roots? | Subsequential limits on selected sizes have support on the whole ordered region. Exact ties also carry positive probability. | Sections 6–10 and 12, written proof |
| Which score sets the cost of a rare pair of exponents? | At the level of the power in the negative log probability, only the free exponent matters. This holds at every sufficiently large size in the limiting estimate. | Theorem 3 and Section 11, written proof |

The selection in the third row can have lower logarithmic density arbitrarily close to one. Both coordinates use the **same** unit $r_n$ for this support statement. Full support does not assert a density. Section 1.5 credits the earlier exponent and upper bounds. For the different question of **how large** a match one can construct, see [Matching uniform attachment trees by branch size](https://www.alphaxiv.org/abs/2612.uniform-attachment-tree-matching).

## Run an example

With Python 3.11 or newer, from this directory, run `python3 -IB example.py`. It also gives a 22-vertex example from page 20. One tree is a star. Every common subtree must therefore be a star. Count one plus the degree at the second root, then one plus the largest degree anywhere. Moving ten leaves from that root to its neighbour changes the scores from 13 and 13 to 3 and 12.

## Reproduce the finite checks

The programs use the standard library and ordinary Python assertions. The [recorded results](verification) are exact enumerations or deterministic examples.

```sh
set -e
python3 -IB checks/finite.py
python3 -IB checks/seeds.py
python3 -IB checks/compositions.py
python3 -IB checks/hubs.py
python3 -IB checks/stems.py
```

* Enumerate 97,828 ordered pairs of rooted shapes through order nine, keeping the multiplicity of each history. Check optima by leaf deletion and compare with a second solver through order eight.
* Test the star against the path on 14,640 ordered pairs of lists of families. The bound is attained in 78 cases. Check the law of family sizes on 65,385 prescribed prefixes and 28,442 simultaneous restrictions.
* Check the bounds for two centres in 108,016 cases. The optima agree in 68,638 of them.
* Test 55,909 pairs with unequal stems, including a sample of 1,689 free comparisons. Equal stems serve as a negative control. Check the exponent arithmetic on 28,899 triples of rational parameters.

## Replay the formal proof

Start with [the statements](Variation.lean) and [the applications](Examples.lean). [Uniform growth](Variation/Uniform.lean) counts each possible parent history once. [Graph drawings](Variation/Draw.lean) and [connected sets](Variation/Graph.lean) give the free optimum. The Lean name for that score is `Graph.size`. A second object called `X` in Lean describes a path bound and is unnecessary in the final graph statements.

[The finite exponent formula](Variation/BasePower.lean), [a bound for missing a fixed power window](Variation/Rapid.lean) and [the mixed moments](Variation/MomentLimit.lean) need no outside hypothesis on random trees. Section 13 describes the shorter formal route for negative powers.

Use the [pinned Lean toolchain](lean-toolchain) and the dependencies in [the manifest](lake-manifest.json). The first command can download several gigabytes. Skip it if the cache is populated.

```sh
lake exe cache get
lake env python3 -IB replay.py
```

[Replay script](replay.py) · [Recorded run](verification/lean.log) · [Axiom queries](VariationAudit.lean) · [File digests](SHA256SUMS)

The script rebuilds 66 project modules in a fresh directory, invokes `leanchecker` on each and checks 98 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. It trusts the imported Mathlib objects and Lean toolchain. The finer probability estimates in Theorems 3–5 and their distributional consequences have written proofs. The replay and finite checks are local verification, with no claim of peer review.

Sarvesh Kapre directed the research. OpenAI Codex selected the question, developed the arguments, wrote the proofs and checks, and drafted the manuscript. The paper and original figures use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code uses the [Apache License 2.0](LICENSE-code). Third-party dependencies retain their own licenses.
