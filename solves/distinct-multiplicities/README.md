# A local law for the sum of distinct multiplicities in a random partition

**Literature update.** Shubham Milind Phal and Gemini’s December 7 Lean theorem gives the same leading constant and n^(−5/4) factor. Stone’s two-parameter estimate also covers the diagonal k = n. Kapre’s conditional law for the number of ones is a separate question. [Comparison and sources](../../PRIORITY.md#distinct-multiplicities)

Preprint 1 • 26 December 2026 • Sarvesh Kapre

[Paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Jovovic, OEIS A403226](https://oeis.org/A403226)

The far-tail estimate gives the leading constant proposed by Jovovic and a conditional fluctuation law for the number of ones.

The paper proves two uniform point estimates, the requested far-right asymptotic and the limiting law for the count of ones under this constraint. The shift and exceptional cases of Lemma 2 have Lean proofs in multiplicity coordinates. The analytic estimates are conventional mathematics. The earlier weak limit is attributed to Part III of the ProveIt report.

## Replaying the proof

With elan and Lean 4.33.1 available, fetch the pinned Mathlib revision and run the following in a clean directory. The build can use several gigabytes of disk and memory.

```sh
set -e
lake exe cache get
lake build
for module in LossShift
do
    lake env leanchecker -v "$module"
done
```

The verification log records the local run against the same pinned Mathlib. Individual project files were compiled with Lean and replayed with leanchecker. Imported Mathlib declarations are trusted. Standard axioms reported by Lean are propext, Classical.choice and Quot.sound. No native decision procedure is required.

## Independent checks

Run from the extracted root. Leave assertions enabled.

```sh
python3 -B checks/multiplicity.py
```

Use Python 3.10 or later. The program compares two independent enumerations of all 1,295,971 partitions through size 50 and checks the diagonal through index 50 against selected table values. The quoted values for comparison are credited to Vladeta Jovovic in OEIS A403226, under CC BY-SA 4.0, and excluded from the original code license.

## Attribution

The accompanying paper identifies earlier work and the use of AI. OpenAI Codex developed the arguments and computational checks and wrote the draft. Nothing in this package certifies priority or independent review.

## Licenses

Manuscript and original illustrations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof and checking code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The licenses of third-party dependencies are unchanged.
