# Exact distance to a reviewer-assignment tie and reversal

On the 151 eligible photos, the minimum is **27 of 755 slots for a tie** and **28 for a strict ResNet50 win over DINO**. The uniform score numerator is −31. The two released assignments attain 0 and +1, respectively. Dividing the numerator by 755 gives the accuracy difference. A slot is one fifth of a photo's grading weight.

## Run the checker

From the repository root, use Python with NumPy and Lean 4.36.0 on your path. The project's Python environment uses NumPy 2.2.6. With Elan, the pinned version can be installed once with `elan toolchain install leanprover/lean4:v4.36.0`.

```sh
PYTHON=.venv/bin/python sh formal/reviewer-assignment/check.sh
```

Set `PYTHON` to another interpreter with NumPy if needed. The script verifies the two input digests, regenerates the Lean input text in memory, compares it byte for byte, and compiles the four modules in a temporary directory. It prints the theorem axioms and uses the bundled `leanchecker` to replay all four modules. The check runs offline with the Lean standard library.

Codex prepared the formalization and ran both the Lean and Python checks on arm64 macOS. Lean 4.36.0 reported exactly `propext` and `Quot.sound` for `weak_duality`, the concrete certificate, both witnesses, `exact_tie`, and `exact_reversal`. The concrete checks use `decide +kernel`. The axioms are propositional extensionality and soundness of the quotient construction. [Theorem statements and axiom commands](Check.lean)

## What is proved

An assignment chooses a natural-number multiplicity for every photo and reviewer. The baseline assigns one slot to each of the five reviewers on every photo. Both witnesses retain exactly five slots on **each** photo. Lean checks the following margins for the baseline and for each witness.

| Prediction stratum | Photos | Assigned slots | Slots for each of the five reviewers |
| --- | ---: | ---: | ---: |
| Agreement | 85 | 425 | 85 |
| Disagreement | 66 | 330 | 66 |

As a check on the distinction between pooled and stratified workloads, Lean constructs a swap on eligible photos 2 and 5. It keeps the tie, all photo totals and all five overall reviewer totals. Reviewer 0 then has 86 agreement slots against a required 85, and Lean proves the swapped assignment infeasible.

Let $d_{ij}$ be the binary expert credit for ResNet50 minus that for DINO. For multiplicities $x_{ij}$, the score numerator is $S=\sum_{ij}d_{ij}x_{ij}$. The number of moved slots is $M=\sum_{ij}\max(x_{ij}-1,0)$. Each transfer contributes once at its destination. [Assignment definitions](Assignment.lean)

The universal lemma allows a price $u_i$ for each photo, a price $v_{gj}$ for each reviewer within each stratum, and a nonnegative score multiplier $\lambda$. Integer coefficients with a common positive denominator $q$ represent rational prices. Write $z=u_i+v_{gj}+\lambda d_{ij}$. Whenever $z\le q$, every natural multiplicity $n$ satisfies

$$
zn+\min(0,-z)\;\le\;q\max(n-1,0).
$$

Summing this inequality and substituting the prescribed photo and reviewer totals proves weak duality for every feasible assignment. For this bank, take $q=\lambda=1$, all reviewer prices zero, and $u_i=1$ exactly on rows with a negative entry and no positive entry. Lean checks all 755 cell inequalities. The photo term is 120, the reviewer term is 0, and the sum of the free-slot corrections is −93. Thus **every assignment with five slots per photo satisfies $M\ge 27+S$**, even with unrestricted reviewer workloads. A tie requires at least 27 moves. A strict win has integer numerator at least 1 and requires at least 28. The explicit witnesses attain both bounds while meeting the stratum workloads. [General proof](Assignment.lean) · [Concrete certificate and minima](Check.lean)

## Where the data enter

The empirical inputs are the project's saved prediction classes and expert ballots. The Python exporter decodes the NPZ, selects model columns 0 and 2 in the bank builder's declared order, and checks every selected vote-row index against an independent lookup by photo and predicted class. It copies the filename, both classes and their optional five raw grades for **all 155 photos** in bank order. From the JSON it copies the signed move triples for targets 0 and 1. Lean constructs the dual prices and computes the objective bounds, transfer counts and achieved scores itself. [Exporter](export_inputs.py) · [Bank builder](../../src/reviewer_assignment_source.py) · [Generated Lean inputs](ReleasedInputs.lean)

Lean checks the raw grade codes and derives the experiment from those literals. Equal predictions yield zero contrast. Different predictions require both ballots. Binary credit is the raw expert code divided by two. Lean filters the roster, numbers its 151 eligible photos consecutively, and applies the JSON moves to the uniform allocation using those zero-based positions. It checks distinct edited cells, in-range indices and nonnegative resulting counts. The kernel proves the finite optimization result conditional on the transcription. The identities of the models and reviewers, the upstream provenance of the grades, and the applicability of this bank to other photos or people are empirical matters. [Eligibility and witness construction](Experiment.lean) · [Grade sources](../../data/rater-audit-sources.json) · [Prediction sources](../../data/linked-reference-sources.json)

| Project input | SHA-256 |
| --- | --- |
| [Reviewer bank](../../data/reviewer-assignment-bank.npz) | `8d5ac7259ccb046739fe84077f7771fd93a3fae93a3b27e57d7c0b5e56ebcef1` |
| [Move witnesses](../../results/reviewer-assignment/reviewer-primary-certificate.json) | `29e16c9bb1c2e6a827783a119dcf0e062d6664d1336c0a0fbe102d7f12449e0f` |

These files match the copies under `data/` and `expected/`, respectively, in the project's reviewer replication archive. In a disposable copy of the repository, `python tests/check_reviewer_assignment.py` also reproduces the optimization and writes its witness JSON. With NumPy 2.2.6 and SciPy 1.15.3, that replay returned exact rational objectives 27 and 28 and reproduced the released witness bytes. Lean verifies the bound from explicit integer prices and the assignments from explicit moves. [Original rational checker](../../tests/check_reviewer_assignment.py) · [Replication archive](../../paper/reviewer-assignment-replication.zip)
