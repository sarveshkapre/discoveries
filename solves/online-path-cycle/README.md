# Closing the path at no extra cost: Optimal online secret sharing on P6 and C7

[Paper](paper.pdf) · [BibTeX](citation.bib) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25665218) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.online-secret-sharing-path-cycle) · [Csirmaz and Tardos, On-line secret sharing (2012)](https://doi.org/10.1007/s10623-011-9540-y)

The optimal ratio of largest share entropy to secret entropy is 7/4 for both the six-vertex path and the seven-vertex cycle.

Lean checks the common dealer and both optima. The equality case has a written proof and separate rational certificates. Near equality is a written deduction. No formula for longer cycles is claimed.

The formal proof of the two optima is in [Unified](proof/Unified.lean) and [OneDealer](proof/OneDealer.lean). The 29 Lean modules use Lean 4.33.1 and [this Mathlib commit](proof/mathlib-revision). In a fresh copy, set M to a built checkout at that revision and run `bash proof/build.sh` with M exported. The optional historical interface comparison requires the preceding release and is outside the main proof.

Run `bash checks/run.sh` for the enumeration, `python3 -B checks/points.py` for the schedule in [the source](closing.tex), and `python3 -IB equality/check.py` for the 48 equality certificates. The executable comparison covers 5,040 orders and 913 nonempty histories. Matching the prose recipe to the program still requires human inspection.

Sarvesh Kapre directed the research. OpenAI Codex assisted with the construction, proofs, formalization and writing.
