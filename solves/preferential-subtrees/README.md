# Common subtrees of preferential attachment trees

Preprint 1 • 26 December 2026 • Sarvesh Kapre

[Paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Bäumler et al., Section 1.3](https://arxiv.org/abs/2609.30098v1)

With high probability the largest match loses a fixed power of the tree size. The bound holds uniformly against any prescribed tree of the same order.

A proposed negative answer to the ordinary preferential attachment question of Bäumler et al., §1.3, third bullet. PA.polynomial_gap in PAMain.lean proves Theorem 1 for degree attachment against any fixed comparison tree of the same order. The planted tree and edge laws are finite recursions. PAGraph.lean specifies the unrooted matching model. See the final section for the correspondence with ordinary graphs. The remaining cases of Theorem 1 and all of Theorem 2 have written proofs only. The earlier disproof for uniform attachment and the canonical matching and Galton–Watson precedents are credited in the paper.

## Replaying the proof

With elan and Lean 4.33.1 available, fetch the pinned Mathlib revision and run the following in a clean directory. The build can use several gigabytes of disk and memory.

```sh
set -e
lake exe cache get
lake build
for module in PABase PALaw PAChild PAMoment PAShort PAQuarter PACosts PAAlign PAMatch PALoss PARoot PAGraph PATop PAAll PASeed PABudget PATail PAMain
do
    lake env leanchecker -v "$module"
done
```

The verification log records the local run against the same pinned Mathlib. Individual project files were compiled with Lean and replayed with leanchecker. Imported Mathlib declarations are trusted. Standard axioms reported by Lean are propext, Classical.choice and Quot.sound. No native decision procedure is required.

## Independent checks

Run from the extracted root. Leave assertions enabled.

```sh
python3 -B checks/pa.py
```

Python 3.10 or later with only the standard library. The test compares exact probabilities to labelled attachment histories, the expected child measure to every planted shape and the unrooted recursion to connected vertex subsets through size nine. The production modules are the 18 files listed above.

## Attribution

The accompanying paper identifies earlier work and the use of AI. OpenAI Codex developed the arguments and computational checks and wrote the draft. Nothing in this package certifies priority or independent review.

## Licenses

Manuscript and original illustrations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof and checking code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The licenses of third-party dependencies are unchanged.
