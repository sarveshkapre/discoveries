# A counterexample to iterated Duchon supercongruences

Peter Bala proposed repeating an exponential transform on the Duchon lattice-path numbers. At the second sequence, the values at indices 1 and 7 are 2 and 4,425,312,797/20. The denominator is invertible modulo 7. Subtracting the first value from the second gives residue 2, where the conjecture requires residue 0 even modulo 343. [Original definition, October 24, 2024](https://oeis.org/A060941) · [Claim record](../../catalog/records/oeis-a060941-iteration.md)

[Roberto Blanco Gómez](https://doi.org/10.5281/zenodo.23433600) proved the preceding family of supercongruences and listed these iterates among the open questions. The manuscript also gives a written carry argument for the earlier result. The formal companion proves the prime-level positive statement for the original Duchon sequence. The [earlier upstream Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/973c49c2abf5de4a536630db442dc8499274564d/proofs/oeis-a060941.lean) addresses that prime-level statement. The counterexample concerns the distinct iteration formula.

[Manuscript (PDF)](paper.pdf) · [TeX source](paper.tex) · [Verification results](verification.txt)

## Reproduce the result

With Lean 4.33.1 installed, run the following in this directory. The manifest pins Mathlib and its dependencies. The Python checker uses only the standard library.

```sh
lake exe cache get
lake build
for file in Duchon*.lean; do
  lake env leanchecker -v "${file%.lean}" || exit 1
done
python3 -I -B verify.py
```

[DuchonCounts.lean](DuchonCounts.lean) proves that the enumerated rows count the paths in the original definition. [DuchonIteration.lean](DuchonIteration.lean) derives the coefficient recurrence from the power series and proves the counterexample. [DuchonBizley.lean](DuchonBizley.lean) proves the positive prime-level result. The [Python calculation](verify.py) counts paths by their final step, evaluates the rational coefficients, and checks 64 examples of the positive congruences.

## Credits

Sarvesh Kapre directed the AI-assisted investigation. The path definitions in [DuchonStatement.lean](DuchonStatement.lean) come from [Dugongue’s upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/973c49c2abf5de4a536630db442dc8499274564d/statements/oeis-a060941.lean). This edition omits its placeholder theorem. The upstream [Apache license](upstream-LICENSE) and [notice](upstream-NOTICE) accompany the file. [DuchonPrimeBlocks.lean](DuchonPrimeBlocks.lean) preserves Alexandre Linhares’s MIT license and credits his residue-block lemmas. No independent specialist review is recorded.
