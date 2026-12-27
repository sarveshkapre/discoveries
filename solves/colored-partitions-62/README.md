# Lean proofs for A Wolstenholme-prime obstruction to a colored partition valuation conjecture

**Literature update.** Zixuan He’s December 4 abstract says the leading residue vanishes at Wolstenholme primes. This implies the obstruction at 16,843. The earlier proof was unavailable. Kapre’s example has a Lean certificate. [Comparison and sources](../../PRIORITY.md#uz-c62-wolstenholme)

Sarvesh Kapre · v1.0.0 · December 2026

[Paper and citation](https://sarveshkapre.com/papers/colored-partitions-62/) · [Hexagon preprint 2612.02706v1](https://hexagonmath.org/2612.02706v1) · [Lean software DOI 10.5281/zenodo.25146707](https://doi.org/10.5281/zenodo.25146707) · [Download the proof ZIP](https://zenodo.org/records/25146707/files/colored-partitions-62-v1.0.0.zip?download=1)

For a colored partition sequence studied by Ulas and Żmija, Conjecture 6.2 predicts exactly three factors of p in the difference at index one for the color parameter one. At p = 16,843 the difference is divisible by p⁴.

Lean verifies the counterexample. The paper gives the leading residue for every prime p ≥ 5 in the one-color parameter case.

[Source problem or prior work](https://doi.org/10.1007/s11139-020-00256-z) · Ulas and Żmija, Conjecture 6.2.

## Reproduction

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory run the following commands. The release build used a clean source directory and a local cache of the pinned dependencies. The log lists the declarations checked with `#print axioms`.

```sh
lake update
lake exe cache get
lake build
lake env leanchecker -v PartitionSeries PrimeSection UlasZmija62 WolstenholmeBinomial WolstenholmeCertificate WolstenholmeScan
```

The optional generator writes WolstenholmeCertificate.lean next to itself. Copy the generator to a scratch directory and run it there. Its output should be byte-identical to the included certificate.

[Verification log](replay.txt) · [Proof revision](https://github.com/sarveshkapre/discoveries/tree/455bd8e7ad35d92e4be0a9a040e54573e6d30ee2/solves/colored-partitions-62)

## Authorship and license

Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript. The original software is available under the [MIT license](LICENSE). External dependencies retain their respective licenses. No priority or peer review is claimed.

## Paper

[Read the paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
