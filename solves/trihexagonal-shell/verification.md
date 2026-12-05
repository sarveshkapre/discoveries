# Verification record

Archive check on December 4, 2026.

The archived `Shell.lean` and its local imports were compiled into a fresh output directory with Lean 4.33.1. The check used prebuilt Mathlib dependencies at `0df444a360eaa60ab8c11dca51a86af692955474`. A separate Lean invocation imported the compiled target and printed its axiom dependencies.

```text
'ExleyTrihexagonal.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The listed declarations depend only on propositional extensionality, classical choice and quotient soundness.

On December 5, 2026, a clean build with the pinned Lean and Mathlib versions reproduced the same axiom list. `lake env leanchecker Shell` independently replayed the compiled module. The standard-library coordinate checker matched the exact Lean hole and shell and returned (31, 23), (73, 35), and (133, 47) for radii one, two, and three (hole size first). It tested through radius twelve, with 1,483 enclosed tiles and 155 shell tiles. The paper proves exterior connectivity in the infinite tiling for every radius.
