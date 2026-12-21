# Growth of initial-permutable binary words

The main declaration is [InitialPermutable.Swap.initial_permutable_growth](A297789RootGrowth.lean). It proves Theorem 1 of *Exponential growth and oscillating ratios of initial-permutable words* by Sarvesh Kapre. The number of words has a stable exponential growth rate even though consecutive ratios do not converge. For the number a(n) of initial-permutable binary words of length 2n−1 up to complementation, the nth root tends to a constant strictly between 1.624 and 1.628.

The key step is to free the incoming bits of a block of rows. To put those bits back into an actual word, start with an alternating prefix and reserve one column. The last reserved position in every row can take either value. This single column pays for all the boundaries, regardless of the height.

Sarvesh Kapre selected the problem and directed the investigation. OpenAI Codex developed the growth argument, implemented the Lean proofs and integer checks, and assisted with documentation. This package extends the [earlier work on successive ratios](https://oeis.org/A297789) and covers the binary growth theorem separately from those earlier results.

The sequence in the paper starts at one. The formal definition uses `a n = originalCount (n-1)` for positive n. The harmless value assigned at zero has no effect on the limit. The earlier definition counts words with first bit one and the odd-prefix equalities. Seven source modules are unchanged from the [earlier public version](https://github.com/sarveshkapre/initial-permutable-words/tree/6446712634265f0a3a6f9cd2c3359ea564a298b7).

## Reproduce

Use Lean 4.33.1 and mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. The toolchain, Lake configuration and dependency manifest are included. With the usual Lean toolchain installed, run the following from this directory.

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build
lake env lean A297789RootGrowth.lean
```

The local check used the pinned cached mathlib and fresh Lean outputs for all 22 project modules. [The build log](rebuild.log) records the order and axiom reports. The source archive excludes compiled modules and mathlib.

## How the proof works

1. [SwapCode](SwapCode.lean) identifies normalized words with legal swap sequences. A nonzero swap at index 2^t(2j+1) requires unequal swaps at j and j+1. A zero sentinel handles j=0.
2. [Diagrams](Diagrams.lean) and [Boundary](Boundary.lean) bound the count between the diagram count with one fewer column and the full diagram count times the number of prefixes. Closing the left boundary uses an alternating prefix and one reserved column. The bound works for every k at least one.
3. [Entropy](Entropy.lean) and [RootLimit](RootLimit.lean) use subadditivity and a bound on the oscillation of the normalized logarithm. They prove root convergence without a numerical certificate.
4. [Horizontal](Horizontal.lean), [Vertical](Vertical.lean) and [Column](Column.lean) split the same diagrams in two directions. [Matrices](Matrices.lean) proves the block recursion, positivity, order and sum-of-entries formula. [Spectral](Spectral.lean) uses Gelfand's formula for the complex matrix to identify the growth rate of the diagram counts with its spectral radius.
5. [PressureBounds](PressureBounds.lean) compares weighted counts. [TreeCheck](TreeCheck.lean) proves that the integer computation implements the transfer matrices. It checks all 256 coordinates of B₈ applied to v = B₈⁸ 1, using the stronger integer multipliers floor(1.6241^256) and floor(1.6274^255)+1. [GrowthTheorem](GrowthTheorem.lean) proves that these imply the strict interval (1.624, 1.628). The final file also proves the equivalent exponent formulation with a little-o error.

## Trust boundary

The convergence, transfer recursion and spectral bounds use only propext, Classical.choice and Quot.sound. The numerical interval and the combined theorem also depend on the Lean compiler through one native_decide certificate. The integer margins themselves use kernel reduction. No proof is admitted. This package covers the binary growth theorem. The finite-alphabet reduction is outside its scope.

## Additional checks

The [grouped replay](tests/replay.log) loads the 22 project modules into a fresh environment containing mathlib and checks for the theorem in the resulting kernel environment. The native certificate remains trusted. The small controls check the two-row example, a passing endpoint, both failing sides and a zero witness. The Python cross-check uses the dense matrix algorithm printed in the manuscript, followed by the stronger integer comparisons used in Lean.

After building, run the following from the package root.

```sh
lake env lean tests/Controls.lean
lake env lean --run tests/ReplayGrowth.lean
python3 tests/crosscheck.py
```
