# Verification record

Archive check on December 4, 2026.

The archived `Solution.lean` and its local imports were compiled into a fresh output directory with Lean 4.36.0. The check used prebuilt Mathlib dependencies at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. A separate Lean invocation imported the compiled target and printed its axiom dependencies.

```text
'DilationChallenge.even' depends on axioms: [propext, Classical.choice, Quot.sound]
'DilationChallenge.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'DilationChallenge.printed55' depends on axioms: [propext, Classical.choice, Quot.sound]
'DilationChallenge.sevenResidues' depends on axioms: [propext, Classical.choice, Quot.sound]
'DilationChallenge.printed56False' depends on axioms: [propext, Classical.choice, Quot.sound]
'DilationChallenge.sevenAllScales' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The listed declarations depend only on propositional extensionality, classical choice and quotient soundness.

To inspect the same declarations after building, run `lake env lean ../Audit.lean` from the [proof directory](proof/). [Versioned registry record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000084&version=2)
