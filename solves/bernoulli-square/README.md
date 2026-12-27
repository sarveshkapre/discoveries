# A square divisor of a primorial-weighted Bernoulli sum

**Literature update.** Two December 24 sources already use index 1,589 and prime 1,709. Pudipeddi’s Lean file proves nonsquarefreeness. The Nontheorems calculation also gives the exact exponent two. Kapre’s December 26 certificate verifies the same witness. [Comparison and sources](../../PRIORITY.md#bernoulli-square)

Preprint 1 • 26 December 2026 • Sarvesh Kapre

[Paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25661839) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.primorial-bernoulli-sum-square-divisor) · [Peter Luschny, OEIS A403966](https://oeis.org/A403966)

No. The term at index 1589 is divisible by 1709² and is nonzero modulo 1709³. The related sign variant A403965 remains outside this result.

The main declarations are PrimBern.conjecture_false in BernFinal.lean and PrimBern.valuation_two in BernResidue.lean. The certificate checks the prime, signed integer value, residue and exact exponent at index 1589 directly from the rational polynomial definition.

BernRows.lean contains the expensive computation. Allow tens of minutes on a laptop and at least 10 GB of available memory. The generator generate.py can recreate BernData, BernRows and BernFinal in a scratch directory. Its output is checked by the proof. Generating the files is unnecessary for verification.

## Replaying the proof

With elan and Lean 4.33.1 available, fetch the pinned Mathlib revision and run the following in a clean directory. The build can use several gigabytes of disk and memory.

```sh
set -e
lake exe cache get
lake build
for module in BernCore BernData BernRows BernFinal BernResidue
do
    lake env leanchecker -v "$module"
done
```

The verification log records the local run against the same pinned Mathlib. Individual project files were compiled with Lean and replayed with leanchecker. Imported Mathlib declarations are trusted. Standard axioms reported by Lean are propext, Classical.choice and Quot.sound. No native decision procedure is required.

## Independent checks

Run from the extracted root. Leave assertions enabled.

```sh
python3 -B checks/verify966.py
gp -fq -s 256M checks/bernoulli.gp
```

Python 3.9 or newer is sufficient for the exact integer recurrence and modular witness. The extra search uses PARI/GP. Its finite negative results for the sign variant do not settle that variant.

## Attribution

The accompanying paper identifies earlier work and the use of AI. OpenAI Codex developed the arguments and computational checks and wrote the draft. Nothing in this package certifies priority or independent review.

## Licenses

Manuscript and original illustrations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof and checking code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The licenses of third-party dependencies are unchanged.
