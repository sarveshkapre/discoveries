# Provenance of the three graph calculations

The unrestricted lower bounds of 17 gates belong to their original contributors in the [OpenGoat proof repository](https://github.com/open-goat/pequalnp-proofs). See [sources.json](sources.json) for the statements, author handles, immutable source links and Git blob IDs.

| Graph | Contributor | How the bound is used |
| --- | --- | --- |
| [136220](https://github.com/open-goat/pequalnp-proofs/pull/177985) | Henri-Mertens | Cited for the unrestricted case only. |
| [136358](https://github.com/open-goat/pequalnp-proofs/pull/180038) | Sheep12358 | Cited for the unrestricted case only. |
| [136418](https://github.com/open-goat/pequalnp-proofs/pull/172323) | Henri-Mertens | Reconstructed from the two seven-input bounds in the original proof. |
| [8401](https://github.com/open-goat/pequalnp-proofs/pull/16459) | tmuniz1901-code | An eight-input, 15-gate lower bound used for one subset argument. |

The first two rows enter last in the certificate. The calculation of the proper restrictions does not rely on those two unrestricted lower bounds. For the third row, [CoreTransfer.lean](CoreTransfer.lean) uses the Base0 and Base1 results of Henri-Mertens. Its nine-edge predicate agrees up to a change of labels. Its ten-edge predicate agrees directly. [Archive136418.lean](Archive136418.lean) extracts the shared routines and two cores, with local imports and namespace declarations. The ten-input conclusion itself was omitted. [Archive8401.lean](Archive8401.lean) changes the import to the local definitions and adds an axiom report.

## Proof engines and changes

- [GraphDefinitions.lean](GraphDefinitions.lean) retains the definitions of gates, circuit evaluation, size and fan-in from [CircuitLowerBounds and MetaComplexity](https://github.com/open-goat/pequalnp-proofs/tree/7da7d81614b93ea808c11ac27f27136942fec385/lean/PEqualNP/Defs). The two files were combined and unrelated definitions omitted.
- [GraphEngine.lean](GraphEngine.lean) and [GraphFaces.lean](GraphFaces.lean) use the method of [Trey Kind, L-meta-1673](https://github.com/open-goat/pequalnp-proofs/pull/6929) with tables and searches for 136220. The 8401 proof credits the same source.
- [Engine.lean](Engine.lean), [Faces16a64.lean](Faces16a64.lean), [LastFace.lean](LastFace.lean) and [GateProof.lean](GateProof.lean) specialize the search from [Sheep12358](https://github.com/open-goat/pequalnp-proofs/pull/178038) to 136358. That line of work builds on adammcarter (11048), tmuniz1901-code (11050) and Trey Kind (1673). [Restricted.lean](Restricted.lean) states the original twelve selected lower bounds and 66 conditional first-gate implications. [AllCases.lean](AllCases.lean) collects all 190 masks used by the search, including intermediate results.
- [Conditional.lean](Conditional.lean) adapts a reduction for 136418 with credit to [Sheep12358 on 136416](https://github.com/open-goat/pequalnp-proofs/pull/165517), ChihweiLHBird (10988) and tmuniz1901-code (11006). The first seven-input core was already present up to relabeling. Its namespace and imports were changed to coexist with the archived proof.
- [NineEngine.lean](NineEngine.lean) specializes the second search engine to the graph left by setting vertex 4 of 136418 to zero. It uses fresh columns, masks, segments, target and edge list. NineFaces supplies 26 subsidiary restrictions. NineHigh, NineOne and NineZero partition the final decision. [NineBound.lean](NineBound.lean) proves the 15-gate lower bound. The unused input keeps the same ten-variable interface.
- [FaceBridge.lean](FaceBridge.lean) extends the second engine's circuit simulation to partial assignments. The two onRestrictions theorems apply to every correct circuit on the indicated faces. The faceFive theorem treats the additional restriction of the nine-vertex graph obtained by setting vertices 0 and 2 to zero.
- [OpenGoat Note 1](https://opengoat.com/papers/note-1) gives the vertex-cover construction and prior lower bounds for forests, cycles and graphs with long threads.

## Certificate format

The first ten bits of a mask fix inputs to zero, and the next ten fix them to one. The tables in [bounds.json](bounds.json) match the 446 sampled bounds with explicit formulas, writing a complete bipartite graph as a pair of disjoint vertex masks.

The keys under **proofs** in [derivations.json](derivations.json) are edge lists written as consecutive digit pairs. The empty string means no edges. The entries are in dependency order. Each ten-character relabeling maps old labels to new ones, with a dash for an omitted vertex. For a subset, the injection is read backwards to recover the selected edges. The **zero** arrays identify the induced graph for each deletion mask from 0 to 1023. Isolated vertices are discarded. [all_graphs.py](all_graphs.py) checks every map and rule, computes cover numbers independently via independent sets and verifies every partial assignment against its original truth table. The paper proves the inference rules. The classification and histograms are checked by Python, outside Lean.

The code and proof files are distributed under the [Apache License 2.0](LICENSE). The edited extracts retain their original authorship. Sarvesh Kapre used OpenAI Codex to develop the restriction analysis, implement and check the certificates and draft the accompanying text.
