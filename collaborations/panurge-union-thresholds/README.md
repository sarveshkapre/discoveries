# Exact thresholds for common intersections in union-closed families

Sunidhi Ashtekar and Sarvesh Kapre · Preprint v1 · 20 December 2026

[DOI 10.5281/zenodo.25468398](https://doi.org/10.5281/zenodo.25468398) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.union-closed-common-intersection-thresholds) · [Abstract](https://sarveshkapre.com/papers/panurge-union-thresholds/) · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](Statement.lean) · [Replay log](Verification.log) · [BibTeX](citation.bib)

## What is proved

Read paper.pdf, then Statement.lean. The latter defines the original finite forcing condition directly and proves panurge_main. The formal theorem concerns finite families of finite subsets of the naturals. Each threshold both forces the desired common intersection and is minimal. The threshold for six members is (k² + 5k)/2 + 6 for every natural k. For example, twelve sets of size at least two can avoid six sharing a pair, but thirteen cannot.

For d ≥ 2 and 0 ≤ u < d, put c = 2^d + u + 1. The threshold is the sum of binomial(k+d,i) for 0 ≤ i ≤ d, plus u + 1, once k is sufficiently large. Theorem.lean defines a concrete sufficient onset. It is very large. No onset optimization or universal polynomiality is claimed. At d = 2 the formula holds for every k.

The written argument in the paper about extending the finite formulation to arbitrary ground sets and the supplementary observation on equality structure are outside panurge_main. The threshold does not imply Frankl’s union-closed sets conjecture.

## Verification

All 21 modules were compiled from source with warnings treated as errors in an initially empty audit directory. The Lean kernel replayed their new declarations with leanchecker. Verification.log joins the recorded group logs. The final statement depends only on propext, Classical.choice and Quot.sound. The replay uses the installed Mathlib dependency environment. It does not recertify the Lean compiler or the whole library. The compilation is separate from journal review or priority assessment.

The proof uses Lean 4.33.1 and [Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Extract the archive in a fresh directory, set LEAN_PATH to the existing build directories of that Mathlib checkout and its pinned dependencies, and run the following with that toolchain on PATH. The script does not fetch packages.

```sh
shasum -a 256 -c SHA256SUMS
sh verify.sh
```

The script builds and replays serially, in dependency order. The original audit used groups of modules. Logs may differ in ordering. The optional small-instance check is independent of the Lean proof. Run python3 check.py with Python 3.10 or newer and assertions enabled. The recorded run used Python 3.14. Each output line gives the ground-set size, number of families with full union, and maxima for k from zero to the ground-set size. The check tests 84 lower constructions as well. The LaTeX source can be compiled with Tectonic.

## Proof map

| Files | Purpose |
|---|---|
| Columns, Closure, Generators | Compress an arbitrary finite admissible family, prove the local budget, choose generators and prove downward closure |
| Six, Upper, Exact | Prove the connected graph bound and derive the least threshold for six |
| Sharp | Construct the family of large subsets and append any number of one-point extensions |
| Layers, Powers | Bound generator sizes, prove the five-member case and deal with lower rank |
| Local, Count, Holes | Establish the two-neighbor and extension lemmas and the missing-set estimates |
| Round, Rounding | Turn concentration of missing pairs into exact equality |
| Light, Density, Core, Gather | Control the number of bad faces and find a common exceptional set |
| Finish, Theorem, Statement | Supply the explicit cutoff and discharge every hypothesis from the original forcing question |

The critical new argument in the higher-rank case is that two extensions of the same face cannot fit into a common small closure budget. This controls both the common exceptional set and the final exact count.

## Sources and authorship

[Panurge’s question](https://mathoverflow.net/questions/233319) suggests unit increments. [Ashtekar’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/219836) and [our earlier paper](../sunidhiashtekar/manuscripts/union-closed/) give the starting point. Our earlier bounds determine the leading term in this range. The new argument establishes the exact threshold. See also [Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/pull/293370) and [Halldon](https://github.com/lefttosolve2/open-math-agents/pull/261898) for counterexamples at other parameters and ideas used here. Sections 1 and 8 give detailed attribution.

Kapre directed the follow-up. OpenAI Codex developed the proof, wrote the Lean and enumeration code, searched for prior work and drafted the manuscript. This is a preprint with no claim of independent peer review.

The paper and its TeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proof and checking code are under the [Apache License 2.0](LICENSE-code).
