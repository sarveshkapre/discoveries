# Verification record

Archive check on December 4, 2026.

The archived `Shell.lean` and its local imports were compiled into a fresh output directory with Lean 4.33.1. The check used prebuilt Mathlib dependencies at `0df444a360eaa60ab8c11dca51a86af692955474`. A separate Lean invocation imported the compiled target and printed its axiom dependencies.

```text
'ExleyTrihexagonal.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The listed declarations depend only on propositional extensionality, classical choice and quotient soundness.
