# Verification record

Archive check on December 4, 2026.

The archived `Solution.lean` and its local imports were compiled into a fresh output directory with Lean 4.36.0. The check used prebuilt Mathlib dependencies at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. A separate Lean invocation imported the compiled target and printed its axiom dependencies.

```text
'SparseRootBound.eight_positive_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The listed declarations depend only on propositional extensionality, classical choice and quotient soundness.

To inspect the same declarations after building, run `lake env lean ../Audit.lean` from the [proof directory](proof/). [Versioned registry record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000034&version=1)

The exact arithmetic checker was also run against the archived paper certificates.

```text
42 orders; exactly row order and column order survive.
Gap: 411 positive coefficients, no negative coefficients
Offset: 308 positive coefficients, no negative coefficients
Slope 1: 100 positive coefficients, no negative coefficients
Slope 2: 165 positive coefficients, no negative coefficients
Small u: 166 positive coefficients, no negative coefficients
Low 0: 392 positive coefficients, no negative coefficients
Low 1: 392 positive coefficients, no negative coefficients
Low 2: 392 positive coefficients, no negative coefficients
Low 3: 392 positive coefficients, no negative coefficients
Near 1: 1254 positive coefficients, no negative coefficients
Near 2: 1254 positive coefficients, no negative coefficients
Far 0: 1820 positive coefficients, no negative coefficients
Far 1: 1820 positive coefficients, no negative coefficients
Far 2: 1820 positive coefficients, no negative coefficients
Far 3: 1820 positive coefficients, no negative coefficients
Hedanbaomi witness signs: + - + - + - + - +
```
