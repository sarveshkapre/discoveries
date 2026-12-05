# Verification record

Archive check on December 4, 2026.

The archived `Solution.lean` and its local imports were compiled into a fresh output directory with Lean 4.36.0. The check used prebuilt Mathlib dependencies at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. A separate Lean invocation imported the compiled target and printed its axiom dependencies.

```text
'OddPart.from_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddPart.exact_values_recur' depends on axioms: [propext, Classical.choice, Quot.sound]
'Publication.finite_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseFour.S_from_Euler_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseFour.four_dvd_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseFour.conjecture_6_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The listed declarations depend only on propositional extensionality, classical choice and quotient soundness.

To inspect the same declarations after building, run `lake env lean ../Audit.lean` from the [proof directory](proof/). [Versioned registry record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000012&version=1)
