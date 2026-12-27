# The exact anti-Ramsey number for set partitions

Preprint 1 • 26 December 2026 • Sarvesh Kapre

[Paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Janjić, Kamčev and Tukara, Question 6.1](https://arxiv.org/abs/2612.30376v1)

The proposed bound is sharp from order five. The new range starts at eight, where the proof also classifies the extremal colourings.

A proposed complete solution of Janjić, Kamčev and Tukara, Question 6.1, and classification for r at least eight. Orders through seven are earlier results. The two Lean modules verify the representative charge from the stated rules and the small arithmetic checks at nine and eleven. The rest is a conventional proof, with reproducible exact integer and rational checks. No claim of first priority or peer review.

## Replaying the proof

With elan and Lean 4.33.1 available, fetch the pinned Mathlib revision and run the following in a clean directory. The build can use several gigabytes of disk and memory.

```sh
set -e
lake exe cache get
lake build
for module in RainbowCharge RainbowSmall
do
    lake env leanchecker -v "$module"
done
```

The verification log records the local run against the same pinned Mathlib. Individual project files were compiled with Lean and replayed with leanchecker. Imported Mathlib declarations are trusted. Standard axioms reported by Lean are propext, Classical.choice and Quot.sound. No native decision procedure is required.

## Independent checks

Run from the extracted root. Leave assertions enabled.

```sh
python3 -B checks/rainbow.py
python3 -B checks/rainbow_audit.py
```

Python 3.10 or newer, assertions enabled. Compare rainbow.py with rainbow.log. The audit reads that log and rederives the ordinary updates with a different implementation, using the Lean-tested replacements at orders nine and eleven. Both implementations were developed by Codex. The search through the earlier cases six and seven is repeated with and without canonical relabelling.

## Attribution

The accompanying paper identifies earlier work and the use of AI. OpenAI Codex developed the arguments and computational checks and wrote the draft. Nothing in this package certifies priority or independent review.

## Licenses

Manuscript and original illustrations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof and checking code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The licenses of third-party dependencies are unchanged.
