# A 1/38 growth bound for Recamán’s sequence

[Six-page paper](paper.pdf) · [Formal recurrence](Sequence.lean) · [Axioms](axioms.txt) · [Replay](replay.txt)

Sarvesh Kapre · 15 December 2026 · Author preprint v1 · [BibTeX](citation.bib)

The upper limit of a(N)/N² is at most **1/38**. The earlier [1/22 argument](https://sarveshkapre.com/papers/witnessed-rise-bound/) counted witnessed rises on arbitrary unit walks. This proof uses both directions of the rule in Clément Chardine’s game. A descent with a witness is forbidden at heights of two or more. The general witness inequality and subquadratic growth remain open here.

OpenAI Codex developed the argument, programs, formal proofs and draft manuscript. Sarvesh Kapre reviewed the argument. This is a partial result without a claim of priority or independent peer review.

## Results

Let a(0) = 0. At step n ≥ 1 subtract n if the result is nonnegative and new. Add n otherwise. S(N) counts the decreases through step N.

- [reach_nineteen](Nineteen.lean) gives 19u(t) ≤ t + 194 for every prefix of every play of Chardine’s game.
- [finite_growth](Effective.lean) proves 38a(N) ≤ N² + 464N(floor(√N) + 3) for every N.
- [growth](Asymptotic.lean) proves limsup a(N)/N² ≤ 1/38.
- [lower_density and half](Subtractions.lean) prove liminf S(N)/N ≥ 9/19 and 2S(N) ≤ N. No limit is assumed.

## Where the proof uses computation

[bounded_record](BoundedRecord.lean) quantifies over arbitrary guides. At a first violation, g(s) = q(u(n) − u(s)) − D(s,n) is positive at every earlier cut. A cut with g(s) ≤ cap must be at height at least two, so its move is forced. The checker fails on larger g. Thus a finite tree can prove a bound for arbitrarily long plays.

[Rank](Rank.lean) proves an upper bound on the area that can be supplied by a given number of descents. [Ordering](Ordering.lean) tests whether an entire collection of earlier origins can fit. [Triple](Triple.lean) gives a kernel-evaluated instance in which any pair survives and the triple fails. [GuideProof](GuideProof.lean) shows that a real counterexample survives every guide. No assumption about the quality of the search is needed.

[CheckNine](CheckNine.lean) checks [guide.txt](guide.txt) with q = 9, cap = 88 and fuel 79. Preserve all 458,597 bytes, including the absence of a final newline. In preorder, byte 35 splits both ways, byte 36 checks a record or forbidden descent, and higher bytes select a subset of requests for a joint test. The maximum leaf depth is 78. [Guide](Guide.lean) checks exact consumption. The subset indices refer to pending rises in reverse chronological order.

[Sequence](Sequence.lean) through [Windows](Windows.lean) formalize the collision and window arguments directly. The proof uses Chardine’s method with block length floor(√N) − 1 starting at N ≥ 16. The formal proof does not import an external Recamán formalization.

All 24 modules passed Lean replay. [Audit](Audit.lean) lists all 58 explicit lemmas and theorems. Seven use one extra compiler-backed axiom for the finite check, including the numerical conclusions. The other 51 use at most propext, Classical.choice and Quot.sound. Kernel replay retains the compiler assumption. [audit.py](audit.py) checks this dependency list and the replay set.

## Reproduction

Use an empty local copy, a C++17 compiler, Python 3 and Lean 4.33.1 with precompiled [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The shell script does not fetch dependencies. Keep other projects with similarly named modules off the search path. From the copy, with M set to the absolute path of that Mathlib checkout, run the following.

```sh
export LEAN_PATH="$M/.lake/build/lib/lean"
for p in "$M"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$p"
done
sh reproduce.sh
```

[reproduce.sh](reproduce.sh) uses a local shared library for evaluation on macOS or Linux. The checked run used macOS arm64. Elsewhere use the same module order with plain Lean, omitting C compilation, linking and the plugin option. Interpreted evaluation can be considerably slower. Compile CheckNine using the path ./CheckNine.lean so include_str can resolve the adjacent guide.

The [generator](guide.cpp) writes only the tape to standard output. Redirection in the script preserves the original. Its 2,606 inconclusive ordering tests kept branches alive. The Lean checker validates all 59,922 leaves separately. [direct.py](direct.py) is a standard-library Python implementation that reconstructs prefix sums and heights from each leaf word. It also exercises five negative controls, the triple, and a sequence example. The saved [generator report](generator.txt) and [independent traversal](direct.txt) document both checks. Neither external program is in the Lean proof.

The [PDF source](paper.py) takes an optional path to Georgia and Arial TrueType fonts. It uses ReportLab. See [citation.bib](citation.bib) for sources.

## Prior work

[Chardine](https://arxiv.org/abs/2612.03291) defines the game and proves the reduction in §§2 to 4. His [open problem notes](https://github.com/eyusd/recaman-growth/blob/main/OPEN.md) explain the down-step identity. The [AFTD report](https://rainwangphy.github.io/aftd-platform/blog/2026-12-13-op-2872/) addresses arbitrary walks. This paper uses both directions of the forced rule for the game. A first crossing in an arbitrary word can have a witnessed descent, so the same argument cannot simply be applied to all words.

## Rights

The paper and original proof materials are provided for reading and verification. This edition grants no separate redistribution license. Lean, Mathlib and the fonts used to render the PDF retain their respective licenses.
