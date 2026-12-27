# Common subtrees of preferential attachment trees

Sarvesh Kapre · Revision 2 · 26 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Examples](Examples.lean) · [BibTeX](citation.bib) · [alphaXiv](https://www.alphaxiv.org/abs/2612.common-subtrees-preferential-attachment) · [First edition](https://sarveshkapre.com/papers/preferential-subtrees/preferential-subtrees-v1.pdf)

Start from an edge. The comparison tree may be any fixed tree of the same order. The embedding may depend on both trees and may match children in any order.

* Theorem 1. [PA.polynomial_gap](PAMain.lean) treats attachment proportional to degree. [PA.independent_gap](PAIndependent.lean) averages the bound over a second independent tree. See [the edge law](PASeed.lean), [the indicator](PATail.lean), [the match recursion](PAMatch.lean) and [rerooting](PAGraph.lean). Section 9 explains the interpretation of these definitions as graph embeddings and ordinary attachment.
* The uniform and other affine cases, the list consequence and all of Theorem 2 have written proofs. Section 7 now bounds every fixed positive moment and large upper deviations. Section 8 proves why the optimal exponent beats fixed birth ranks. The exponent is variational. The explicit saving for degree attachment is about 2 × 10⁻¹⁶⁴.
* [Stone, Theorem 1](https://github.com/blakestone-x/math/blob/b91424a12f5e721da54ffe98572b98c8e8d6f031/Probability/Baumler-et-al-Affine-PA-Common-Subtree-Polynomial-Gap-20261224/paper.tex) predates our first version and already treats the affine two-random-tree question. The fixed host and optimal growth rate require distinct conclusions. The paper specifies which earlier records were available as abstracts alone.
* The checks compare the slot process and labelled histories, the optimum over 2,910 ordered free-tree pairs with connected subsets, and a size-biased branch law in four models with exact rational probabilities.

## Proof supplement · 27 December 2026

[Read the supplement](GROWTH.md) · [Lean interface](Growth.lean) · [Ten examples](ExamplesGrowth.lean) · [Audit](GrowthAudit.lean) · [Replay](verification/growth-replay.txt)

The [finite experiment](Growth/DegreeMoments.lean) now bounds every positive moment for degree attachment against an arbitrary fixed host and against a second draw. The supplement also shows how to remove both logarithms from the moment bound of Theorem 2. Its [Lean reduction](Growth/Rates.lean) derives both logarithmic limits, the stronger moment estimate and the tail from specified branching, clock and repetition laws. Constructing those laws on the attachment trees remains outside the formal proof. The v2 PDF is unchanged.

The clean replay built and kernel-checked 64 local modules including the original proof, its examples, the new sources and callers. All 45 additional axiom queries report only standard axioms. After fetching the dependencies below, run the following commands from the package directory. The replay puts all local objects in a fresh temporary directory and expects the pinned dependency cache. See [the exact finite tests](checks/growth.py) and [the recorded results](checks/growth.log).

```sh
lake env python3 -IB replay_growth.py
python3 -IB checks/growth.py
```

## Reproducing the checks

Run these commands in this directory with elan, a POSIX shell and Python 3.10 or later. Fetching the pinned dependencies and the Mathlib cache needs a network connection on first use. The enumeration scripts require only the standard library. The figures are part of the LaTeX file. Compile it with Tectonic or with pdfLaTeX twice.

```sh
set -e
lake exe cache get
lake build
for m in PABase PALaw PAChild PAMoment PAShort PAQuarter PACosts PAAlign PAMatch PALoss PARoot PAGraph PATop PAAll PASeed PABudget PATail PAMain PAIndependent
do
  lake env leanchecker -v "$m"
done
lake env lean -o Examples.olean Examples.lean
LEAN_PATH=".:$(lake env printenv LEAN_PATH)" leanchecker -v Examples
python3 -IB checks/branch_law.py
python3 -IB checks/pa.py
```

[Replay record](verification/lean-replay.txt) · [Caller and axioms](verification/caller.txt) · [File digests](SHA256SUMS)

The recorded run compiled fresh project objects using Lean 4.33.1 and a local Mathlib cache with the dependency manifest supplied here. It ran the Lean kernel checker separately on every project module and the standalone caller. The cache and imported dependencies are trusted. No project-specific axioms occur in the reported dependencies. The named results use propext, Classical.choice and Quot.sound. The finite scripts test examples independently of Lean. Passing them does not establish the general claims, priority or peer review.

OpenAI Codex developed the mathematical arguments, formal proofs, examples, checks and manuscript under the author's direction. The paper and original figures use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code uses [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). Third-party dependencies retain their own licenses.
