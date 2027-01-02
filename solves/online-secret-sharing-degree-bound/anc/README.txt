Online secret sharing below the degree bound
Sarvesh Kapre

What to read first
------------------
Start at lean/Sharing/Model/Policy.lean. In a common policy the dealer must
choose the rule before the family is known. In the tailored model the dealer
knows the family before choosing the rule but has to cover every ordering.
The degree cap can be used in choosing the rule in both models.

The main import is lean/OnlineSharing.lean. The declarations
OnlineSharing.additive_limits and OnlineSharing.relative_limits are in
lean/Sharing/Results/Limits.lean. Look in lean/Sharing/Results/DegreeTwo.lean
for the reduction of the additive question to degree two. The fixed
higher-cap optimum and the exact nonlinear optimum for one triple and two
pairs remain distinct questions.

Pages 43-44 give a reading guide. See lean/Examples.lean for applications,
lean/Audit.lean for the axiom checks and claims.py for 15 paired tests of
the theorem statements. The finite witness in tests/prefix5.txt concerns
an entropy relaxation. It does not construct an online policy.

Quick checks
------------
Extract the entire submission. In the directory containing this README
and verify.py, run either command with Python 3.10 or later.

    python3 -IB verify.py
    python3 -IB verify.py --finite

The first checks the file inventory, hashes, and saved verification records.
The second also runs all 12 finite programs and compares their output with
the records in verification. The recorded run used Python 3.14. Both use
only the Python standard library. Neither command recompiles Lean.

New kernel replay
-----------------
Use Lean and leanchecker 4.33.1, with the external revisions listed in
lean/dependency-pins.json. The Mathlib commit is
0df444a360eaa60ab8c11dca51a86af692955474.
Prebuild the dependencies separately. The cache used here contains a
lake-manifest.json with the same package names and revisions and one
compiled import root per package, e.g. packages/mathlib/Mathlib/Tactic.olean.
Use a local scratch directory.

    export PATH="/path/to/lean-4.33.1/bin:$PATH"
    export MATHLIB_ROOT="/path/to/pinned-cache"
    export TMPDIR="$(mktemp -d)"
    python3 -IB claims.py

Alternatively, unset MATHLIB_ROOT and set M to a clean, compiled checkout
of Mathlib at the specified revision. The script checks the checkout and
uses the installed dependency objects.

The script compiles all 216 modules in an empty directory, checks 83
axiom reports, replays the modules, and replays OnlineSharing and its
imports in a fresh environment. Finally it checks the 15 exact applications
and 15 changes of type against the new objects. A type mismatch rules out
that particular proof term for the new type. It does not disprove the
modified claim.

These checks trust Lean, its libraries and the external dependency cache.
The checksums are unsigned. The prose includes separate arguments, among
them the reduction on page 16 from mixed group sizes to uniform groups.
Judging model fidelity, attribution and priority requires a separate review.

The author set the research direction. OpenAI Codex developed the
constructions and proofs, formalized them and prepared the checks, manuscript
and figures. See the paper's contribution statement.
