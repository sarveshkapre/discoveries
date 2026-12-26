# Opposite pairs and distinct partial sums in a prime field

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/69443d52964e5c9a688dae9f628287b606f43c2b/solves/prime-field-orderings) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25649749](https://doi.org/10.5281/zenodo.25649749) · [Download the proof ZIP](https://zenodo.org/records/25649749/files/prime-field-orderings.zip?download=1)

A counterexample over an odd prime field reduces to a zero-sum set without increasing its size or its number of unpaired elements. Lin’s constructions give valid orderings for at most four unpaired elements. A determinant bound that counts opposite pairs separately gives the five-unpaired case through size 21 for primes above 600,917.

Six Lean modules cover the reduction, the two-step criterion, a periodic extension lemma and the projected row bound. A separate verifier checked 69,074,944 prime-47 orderings in a specified family.

The paper uses Zexin Lin’s inverse-pair and three-hole constructions and adapts his height argument to the nonempty-prefix problem. Peiru Kuang and Yan Wang cover sufficiently large sets. The estimate here depends explicitly on the number of opposite pairs.

[Erdős problem 475](https://www.erdosproblems.com/475) · [Lin on inverse pairs](https://github.com/oscar030406/math-conjecture-blitz/blob/acd18fd8338d0d486c06b76bf417a5734298b9d5/alspach-strong-sequenceability/docs/inverse-pairs.md) · [Lin on unpaired elements](https://github.com/oscar030406/math-conjecture-blitz/blob/acd18fd8338d0d486c06b76bf417a5734298b9d5/alspach-strong-sequenceability/docs/three-unpaired.md) · [Lin, Section 9](https://aixiv.online/abs/2611.03107) · [Kuang and Wang](https://arxiv.org/abs/2612.02209)

## Replay

[ZeroReduction](ZeroReduction.lean) proves the simultaneous reduction using [CycleCut](CycleCut.lean) and [InverseBudget](InverseBudget.lean). [BoundaryPaths](BoundaryPaths.lean) checks both directions of the extension test. [PeriodicExtension](PeriodicExtension.lean) handles a run in the complement. [ProjectedRows](ProjectedRows.lean) checks the squared length calculation. The rank and determinant arguments, Lin’s constructions and the finite enumeration are separate. The stream uses C++17 and the OpenSSL development headers and libcrypto. Add the local OpenSSL include and library paths if needed. The generator sends its binary output to the verifier. Compare its counts and SHA-256 with [verification.json](verification.json) and ignore elapsed time. The second Python script tests the row formula, small cyclic words and rejection of eight damaged prime-17 streams.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v BoundaryPaths
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CycleCut
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v InverseBudget
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PeriodicExtension
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ProjectedRows
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ZeroReduction
python3 -IB check.py
c++ -O3 -std=c++17 exceptional_generator.cpp -o exceptional_generator
c++ -O3 -std=c++17 exceptional_verifier.cpp -lcrypto -o exceptional_verifier
./exceptional_generator 47 | ./exceptional_verifier
python3 -IB tests.py
```

## Authorship

Sarvesh Kapre is the author. OpenAI ChatGPT assisted the initial study and computation. OpenAI Codex developed the projected bound and periodic extension, wrote the Lean proofs, checked the computation and drafted the paper. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
