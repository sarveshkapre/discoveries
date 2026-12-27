# Matching uniform attachment trees by branch size

Sarvesh Kapre · Author preprint · 27 December 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Run the example](example.py) · [Lean theorem](Ranked.lean) · [BibTeX](citation.bib) · [alphaXiv](https://www.alphaxiv.org/abs/2612.uniform-attachment-tree-matching)

Two trees grow independently. Each new vertex picks an older vertex uniformly and attaches to it. How many vertices can we keep in a tree common to both? Paths must stay paths of the same length. There are no labels to match.

[Bäumler et al., §1.3, page 7](https://arxiv.org/pdf/2609.30098v1#page=7) asked whether the match can reach $n^{0.9}$ with high probability. **Yes, even when the two original roots must correspond.** Here “with high probability” means the probability tends to one as both trees grow to size $n$.

## Try it on 12 vertices

In Figure 1 both roots have branches of sizes 6 and 5. Matching by size gives 8 vertices. Looking one generation further reveals that the long path is on opposite sides of the two splits. Switching partners gives 11. The program prints both lists of vertex pairs and checks the edges. It numbers the root 0, where the paper uses 1.

A switch can hurt on a particular pair of trees. The [small test](small.py) includes an eight-vertex example where the count drops from 7 to 6. The gain proved in the paper is in the exponent as the trees grow.

## What is proved

| Question | Conclusion | Evidence |
| --- | --- | --- |
| Can we reach the proposed power? | At least $n^{0.92}$ vertices with high probability. | Sections 2 and 3, with the complete existence proof in Lean. |
| How well does sorting by observed size do? | The one-generation exponent is between 0.92782888 and 0.92782889. Keeping even the first six ranks suffices for 0.92. | Section 4 and Appendix A. |
| Does looking one generation further help? | Three possible exchanges per window suffice for $n^{0.93}$. | Sections 1 and 4 and Appendix B. |
| What does a longer look buy? | Doubling the number of generations strictly improves the best exponent. The gap to the fully informed exponent is at most a constant divided by the window length. | Sections 4 to 6. Windows advance by their full length. |
| What if the roots are free? | The same exponent $\gamma$ lies strictly between 0.93 and 0.99. The uniform stretched exponential moment at scale $n^\gamma$ has optimal power $1/(1-\gamma)$. | Sections 6 to 9 and Appendix C. The lower bound still loses logarithmic factors. |

The last four rows have written proofs. The arithmetic checks below cover the numerical bounds. The earlier [preferential attachment paper](https://www.alphaxiv.org/abs/2612.common-subtrees-preferential-attachment) already gives existence of a growth exponent, including the uniform case. The [prior Lean proof of an upper gap](https://github.com/lefttosolve2/open-math-agents/pull/122274), other approaches and related models are discussed in Section 1.3. No claim of a limiting distribution or of priority for the upper gap is made here.

## Check the statement first

[Ranked.uniform_tree_lower](Ranked.lean) states that the proportion of ordered pairs of parent arrays whose largest common rooted subtree has fewer than $(n+1)^t$ vertices tends to zero for every real $t\le23/25$. The parameter $n$ counts **nonroot** vertices. There are $n!$ possible arrays on each side and every pair has the same probability.

* [Vertices](Ranked/Vertices.lean) defines the maximum over parent-closed vertex sets. The embedding fixes the root, is injective on that set and commutes with parents. `Embeds.reflects` checks both directions of edge preservation.
* [Examples](Examples.lean) applies the theorem at $9/10$ and $23/25$. A three-vertex path and a three-vertex star admit only two matched vertices if their roots are respectively an end and the centre. Forget the roots and all three match.
* [Deletion](Ranked/SizeBias.lean), [sampling](Ranked/Sampling.lean) and [uniformity](Ranked/Uniform.lean) connect independent uniforms, ranked stick lengths and the uniform law on parent arrays. The proof builds the law explicitly.
* [The 20-rank inequality](Ranked/Twenty.lean), [successful blocks](Ranked/Selection.lean), [amplification](Ranked/Lower.lean) and [matching](Ranked/Matching.lean) give existence using limiting ranks. This proof does not need any decimal bounds from the appendices. Matching the observed sizes is a further argument in Section 4.

## Reproduce the checks

Run these commands from this directory with Python 3.11 or newer and assertions enabled. Only the standard library is needed. The last three checks may take longer.

```sh
set -e
python3 -B example.py
python3 -B small.py
python3 -B checks/hand.py
python3 -B checks/paths.py
python3 -B checks/restart.py
python3 -B checks/ranks.py
python3 -B checks/switches.py
python3 -B checks/upper.py
```

The finite checks cover 15,018 ordered pairs of histories through size six, 16,032 ordered pairs of rooted shapes through size eight, 46,233 choices of a history and cutoff, and 71,980 triples of composition parameters. The last two numerical targets are a two-generation score above 1.00016947 and an upper contraction coefficient below 0.985. The finite tests alone cannot prove an asymptotic claim.

With the [pinned Lean version](lean-toolchain), Lake and a populated Mathlib cache, run the following. The first command can download several gigabytes. Skip it if the pinned dependencies are already available.

```sh
lake exe cache get
lake env python3 -IB replay.py
```

[Replay script](replay.py) · [Recorded run](verification/lean.log) · [Axiom queries](RankedAudit.lean) · [File digests](SHA256SUMS)

The recorded run used Lean 4.33.1 and a prebuilt dependency cache for the revision in the [manifest](lake-manifest.json), supplied through `MATHLIB_OBJECTS`. The script builds fresh project objects, invokes `leanchecker` on all 49 modules and checks 58 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. It trusts the imported Mathlib objects and the Lean toolchain. The record documents a local replay. It does not imply independent peer review.

Sarvesh Kapre directed the research. OpenAI Codex selected the question, developed the arguments, wrote the proofs and checks, and drafted the manuscript. The paper and original figures use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code uses the [Apache License 2.0](LICENSE-code). Third-party dependencies retain their own licenses.
