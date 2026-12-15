# Proof guide and sources

Sarvesh Kapre · December 2026

The point is fixed. Multiplicity counts consecutive vanishing Taylor coefficients of one nonzero sum of cubes. It does not count the distinct positive roots. [NathanNT's question and account of earlier progress](https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex#L677) is the starting point. The polynomial problem remains open in this work. Aargau gives nine as an upper bound. The earlier order-seven construction, the common-root analysis and the descent modulo five are due to [maxkieff](https://github.com/open-goat/pequalnp-proofs/discussions/21999#discussioncomment-19903895). NathanNT describes the interpolation method, a computation through span 32 and a nonpolynomial example of order nine. See also the [prior span-64 code](https://github.com/sarveshkapre/pequalnp-proofs/tree/6623f56f248065441749a430db1da34eaeed3170/notes/sparse-cube-span-64). The same span-64 calculation is included here for reproducibility.

## Formal statements

Start with [NecessaryEight.lean](NecessaryEight.lean). Its theorem necessary_eight applies to the two-term Arm representation over real polynomials. With an arbitrary nonzero real evaluation point and nonzero weighted sum, multiplicity at least eight implies that every weight and every input value is nonzero and the three weighted exponent means are pairwise distinct. Neither nonvanishing nor distinct exponents are assumed. The statement also allows negative coefficients and evaluation points.

* [CubeMoments.lean](CubeMoments.lean) contains lines 1–722 of Aargau's [L-gct-234 proof](https://github.com/open-goat/pequalnp-proofs/blob/b268b4137498b0089b15f32291548d70d2311028/lean/PEqualNP/Outside/L_gct_234.lean). Git blob a7437aa7aa33579f0638f10d781ce197a0ff987c. A header and namespace closures were added and trailing whitespace was normalized. It supplies, among other tools, the centered mixture lemma. This is a credited extract, not a new proof of the general bound.
* [EqualMean.lean](EqualMean.lean) uses seven moments and handles zero variances. [SingleInput.lean](SingleInput.lean) adapts Aargau's lines 398–445, 796–821 and 881–946, using the equations only through index four after the triple zero. The integer-exponent obstruction uses rationality and a nonsquare discriminant. [BinomialOrder.lean](BinomialOrder.lean) proves the one-vanishing result including the zero polynomial and verifies maxkieff's sharp example.
* [CommonDescent.lean](CommonDescent.lean), [CommonMoments.lean](CommonMoments.lean) and [CommonRoot.lean](CommonRoot.lean) formalize the earlier maxkieff result. The width calculation adapts Aargau's normalized mixture calculation on lines 488–560, replacing the higher-moment obstruction with maxkieff's arithmetic argument. Degenerate weights are included. The last file passes from five constraints on the vanishing cubes to all their moments.
* [Replay record](replay.txt) lists axiom reports and individual kernel runs. The proof uses Lean 4.36.0, the pinned Mathlib checkout in the manifest and its dependencies. The computer-algebra conclusions below are separate.

## Written arguments and finite certificates

The eight companion notes originated in November 2026. Their references and replay paths have been updated. A later section may sharpen an earlier threshold. The saved count tables and masks are comparison inputs for the checkers. The December replay is summarized at the package root.

1. [One input vanishes](originals/one-vanishing-cube/README.md) and [coincident means](originals/equal-mean/README.md) give the basic moment arguments.
2. [Two symmetry classes](originals/distinct-eight/README.md) gives degree and field computations, including the nonvanishing real-exponent example of order eight. The two summands exchanged by reflection include their weights.
3. [Residues](originals/residue-sieve/README.md) explains the rank certificates. [Span 64](originals/overlap64/README.md) gives the earlier two finite computations and positive controls.
4. [Four and six endpoints](originals/unrestricted/README.md) includes the exact span-65 extension and the restriction on arithmetic progressions.
5. [Five endpoints](originals/five/README.md) contains the lower-dimensional collision cases, compatibility test, progression restriction and census to 96. The finite counts include dilations.
6. [Eleven expanded powers](originals/eleven/README.md) establishes finiteness, the height bound and algebraic lifts. The degree product is an upper bound, not an enumerated list. The polynomials are generated from the equations. [audit_tables.py](audit_tables.py) compares all three output digests, all 44 residue masks and three independent count formulas. [recount_height.py](recount_height.py) recounts the candidate ratios from the masks, and [check_height_exceptions.py](check_height_exceptions.py) checks the eleven eligible exceptions. The original two independent ranges each reach height 10,000. The isolated endpoints are unrestricted.

## Extension to height one million

The December calculation combines the 44 validated prime masks. The two orientations in [sweep.cpp](sweep.cpp) use different orders and pack 7 or 8 primes before testing the remaining rules. [ratio_mask.py](ratio_mask.py) works directly from the hexadecimal reference masks, inverts residues and indexes denominators in bands. Each method keeps multiples until the last step. They agree on 1,000,001,000,000 signed pairs and on 5,766,664 surviving multiples of fifteen ratios. Four ratios repeat connected nodes. Both projections exclude the other eleven. The three scans use the same underlying modular certificates. Agreement of the counters does not verify the p-adic argument by itself.

Use the main [replay instructions](REPRODUCE.md) for this extension. The height bound applies only with five distinct input exponents. The six-exponent branch does not inherit it.

OpenAI Codex assisted in developing the arguments and in writing, adapting, checking and documenting the code. The [Apache 2.0 license](LICENSE) applies to the code. Original mathematical text is offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The cited works and dependencies retain their own licenses.
