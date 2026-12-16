# Binding in hybrid key encapsulation with an exposed seed

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/31149437731714de308924ff0d0a117ea309107b/solves/hybrid-binding-composition) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268780](https://doi.org/10.5281/zenodo.25268780) · [Download the proof ZIP](https://zenodo.org/records/25268780/files/hybrid-binding-composition-lean-v1.0.0.zip?download=1)

For a fixed choice of ciphertext fields and an exposed master seed, full inclusion gives a universal binding guarantee in a specified class of combiners. Every proper choice has a counterexample when the ingredients may be designed together. A separate calculation gives the exact overlap probability for independent components.

Eight Lean files check finite steps and an enumerator checks nine examples. The computational reductions are written arguments. The counterexample concerns a class of models and makes no finding about a deployed system.

Krämer, Struck and Weishäupl study field selection. Connolly and coauthors, Stebila and Steckel, and the CFRG editors analyze binding and the distinction between expanded and seed formats. The example here uses abstract, jointly designed ingredients.

[Krämer, Struck and Weishäupl on combined KEMs](https://eprint.iacr.org/2025/1416) · [Connolly et al. on binding](https://eprint.iacr.org/2025/1397) · [CFRG editor draft, Section 6.4.2](https://cfrg.github.io/draft-irtf-cfrg-hybrid-kems/rglc-fixes/draft-irtf-cfrg-hybrid-kems.html) · [Analysis by Stebila and Steckel](https://github.com/ProofFrog/examples/blob/main/applications/cfrg-hybrid-kems/REPORT-CFRG-20260722.md)

## Replay

Run the enumerator with Python 3.11 or later and assertions enabled. Compare its JSON output with models.json. The small examples use finite toy alphabets.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v AcceptanceProduct
lake env leanchecker -v DependencyClosure
lake env leanchecker -v EventCuts
lake env leanchecker -v FilteredCombiner
lake env leanchecker -v FiniteGames
lake env leanchecker -v SeedExposure
lake env leanchecker -v TaggedWrapper
lake env leanchecker -v TriangleHashes
python3 -IB independent_verifier.py
```

## Authorship

Sarvesh Kapre directed the work. OpenAI Codex developed arguments, wrote code, ran checks and drafted the preprint. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
