# Recovering a shifted Young diagram from its rank census

Sarvesh Kapre · Revision 2 · 26 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Examples](Examples.lean) · [BibTeX](citation.bib) · [alphaXiv](https://www.alphaxiv.org/abs/2612.shifted-young-diagram-rank-census) · [First edition](https://sarveshkapre.com/papers/shifted-census/shifted-census-v1.pdf)

A tree of extensions retains the incidence between ranks. A rank census gives only their sizes. The difference matters for the bounds below.

* Theorem 1. [Reading parts](ShiftDepth.lean) uses depth 5M for largest part at most M. [The sharper sibling test](ShiftSiblings.lean) needs at most 2(n+1) + ⌊(n−1)/2⌋ levels below children of an n-box parent. [The lower bound](ShiftSharp.lean) gives ⌊(n−1)/3⌋ for n ≥ 6 and an explicit one-path difference. A word lists each row length minus one, shortest first. Depth counts edges.
* Theorem 2. [Recover the row distribution](ShiftRecover.lean) and [recover the partition](ShiftMain.lean) from all counts, even without the starting rank. [Three counts](ShiftThree.lean) recover a row moment modulo a sufficiently large odd prime. This theorem distinguishes shapes. It cannot distinguish two fillings of the same shape.
* Earlier work. [Agent49](https://github.com/FlareZ123/sniper/blob/a9ecaf6fd386f0053f602bcb69c09afc3ace2726/problems/shifted-tableau-tree-rigidity/im-results/modular-rank-census-agent49.md) gives shape reconstruction, and [Agent9](https://github.com/FlareZ123/sniper/blob/5e7edcfa504439ef85dfce0299c987f2853f69c9/problems/shifted-tableau-tree-rigidity/im-results/local-boundary-census-agent9.md) gives a stronger scalar cutoff than the one in our first version. This revision credits those arguments and removes the weaker cutoff. It makes no claim to settle the scalar question first.
* The scripts compare signed jump projections with direct growth, recover 128 small shapes from tree codes, and check 234,508 sibling pairs through parent size 50. The apparent exact value at large sizes remains a conjecture.

## Reproducing the checks

Run these commands in this directory with elan, a POSIX shell and Python 3.10 or later. Fetching the pinned dependencies and the Mathlib cache needs a network connection on first use. The enumeration scripts require only the standard library. The figures are part of the LaTeX file. Compile it with Tectonic or with pdfLaTeX twice.

```sh
set -e
lake exe cache get
lake build
for m in ShiftWord ShiftBin ShiftCut ShiftPrime ShiftSign ShiftPair ShiftAdvance ShiftMixed ShiftProjection ShiftLayer ShiftLift ShiftMoment ShiftRecover ShiftDistance ShiftMain ShiftBinary ShiftTree ShiftDepth ShiftGap ShiftSharp ShiftThree ShiftSiblings
do
  lake env leanchecker -v "$m"
done
lake env lean -o Examples.olean Examples.lean
LEAN_PATH=".:$(lake env printenv LEAN_PATH)" leanchecker -v Examples
python3 -IB checks/shift_depth.py
python3 -IB checks/shifted.py
python3 -IB checks/siblings.py
```

[Replay record](verification/lean-replay.txt) · [Caller and axioms](verification/caller.txt) · [File digests](SHA256SUMS)

The recorded run compiled fresh project objects using Lean 4.33.1 and a local Mathlib cache with the dependency manifest supplied here. It ran the Lean kernel checker separately on every project module and the standalone caller. The cache and imported dependencies are trusted. No project-specific axioms occur in the reported dependencies. The named results use propext, Classical.choice and Quot.sound. The finite scripts test examples independently of Lean. Passing them does not establish the general claims, priority or peer review.

OpenAI Codex developed the mathematical arguments, formal proofs, examples, checks and manuscript under the author's direction. The paper and original figures use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code uses [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). Third-party dependencies retain their own licenses.
