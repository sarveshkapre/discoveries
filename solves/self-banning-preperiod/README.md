# Positive preperiod in the self-banning rows of OEIS A398589

For every starting value `k > 2`, the initialized greedy row is not periodic from its first term. More precisely, for every proposed period `p > 0`, some index `t` satisfies `r (t + p) ≠ r t`. With the [separate eventual-periodicity theorem](https://github.com/lefttosolve2/open-math-agents/pull/60555), this proves that the least preperiod is positive.

The proof rules out a late copy of the startup block `k, k+1, …, 2k`. Assuming such a copy forces incompatible values at one earlier position. The proof handles odd `k`, even `k ≥ 6`, and `k = 4`.

The stronger theorem `catalog_mismatch_on_startup` gives a witness `t ≤ k` for **every** positive shift, not just shifts aligned to the eventual tail. Equivalently, the opening block occurs only at index zero. The first-symbol clock confines any earlier candidate copy to the first four positive multiples of `k + 1`; the gap rule excludes them.

## Prior work

The positive-preperiod conclusion already follows from [Tyler B. Hughes’s December 1 preprint](https://mathdiscoveries.org/results/self-banning-rows-opening-run-departure) and its [December 3 Lean record](https://delphi.science/r/palomar/PALOMAR-2026-12-03-000038). Hughes identifies the exact mismatch at aligned starts of the periodic tail. A sufficiently large common multiple of any hypothetical pure period and the tail period would be one of those starts. This package gives a direct proof and checks arbitrary positive shifts; it makes no priority claim.

## Replay

With [Elan](https://lean-lang.org/install/) installed, run these from this directory:

```sh
lake exe cache get
lake build
lake env lean CatalogBridge.lean
```

[Preperiod.lean](Preperiod.lean) is the standalone proof. [CatalogBridge.lean](CatalogBridge.lean) checks the conclusion against the definition in the [merged Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/b809331e1e17e404fb420a2076f9b8c4d868f0e1/statements/oeis-a398589.lean). The bridge imports the definitions only, not the original catalog theorem or its placeholder. Its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`.

Problem: [OEIS A398589](https://oeis.org/A398589), Joshua B. Weinstein. See also the [existing research discussion](https://github.com/the-omega-institute/trureturing/issues/16079) on the exact preperiod question. This package does not claim the earlier eventual-periodicity result.
