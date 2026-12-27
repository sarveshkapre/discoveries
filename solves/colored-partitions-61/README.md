# Lean proofs for Dilation congruences for colored binary partitions with extra unit colors

**Literature update.** An AI-assisted MathDB draft dated November 3 and archived November 19 proves the bounds and excludes equality for the entire class m ≡ 15 modulo 16, with the unit colors counted twice. Kapre’s December 12 work includes a Lean check for m = 15. [Comparison and sources](../../PRIORITY.md#uz-c61-sharpness)

Sarvesh Kapre · v1.0.0 · December 2026

[Paper and citation](https://sarveshkapre.com/papers/colored-partitions-61/) · [Lean software DOI 10.5281/zenodo.25146689](https://doi.org/10.5281/zenodo.25146689) · [Download the proof ZIP](https://zenodo.org/records/25146689/files/colored-partitions-61-v1.0.0.zip?download=1)

Consider partitions into powers of two with 2m colors for unit parts and m colors for larger parts. At m = 15 the difference between the counts at 4n and n is divisible by 2 raised to 7 + ν₂(n) for every positive n. This refutes the proposed sharpness in Conjecture 6.1.

The formal proof covers m = 15. The written proof extends the strict bound to every positive m congruent to 15 modulo 16 and treats the other parity classes.

[Source problem or prior work](https://doi.org/10.1007/s11139-020-00256-z) · Ulas and Żmija, Conjecture 6.1.

## Reproduction

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory run the following commands. The release build used a clean source directory and a local cache of the pinned dependencies. The log lists the declarations checked with `#print axioms`.

```sh
lake update
lake exe cache get
lake build
lake env leanchecker -v Certificate EvenColors PartitionSeries Propagation SectionBasis Seeds Seven UlasZmija61 WeakSection
python3 -I -B verify.py
```

[Verification log](replay.txt) · [Proof revision](https://github.com/sarveshkapre/discoveries/tree/455bd8e7ad35d92e4be0a9a040e54573e6d30ee2/solves/colored-partitions-61)

## Authorship and license

Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript. The original software is available under the [MIT license](LICENSE). External dependencies retain their respective licenses. No priority or peer review is claimed.

## Paper

[Read the paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
