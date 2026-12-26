# Integer and rational lines under reduction modulo a prime

The points (0, 1) and (2, 2) would force an integer line to have slope 1/2. An integer line can hit one point. Modulo any odd prime, 2 has an inverse, so one modular line hits both. This refutes the positive-gap formulation of Conjecture 5.37 recorded by the AICR catalog. The order of subtraction in Definition 5.36 as printed in the source paper gives a different statement. [AICR 0074](https://aicr.info/c/0074/) · [Doerner, Haitner, Ishai and Makriyannis](https://eprint.iacr.org/2025/1722)

The [one-page paper](paper.pdf), [TeX](paper.tex) and [Python checker](verify.py) reproduce Sarvesh Kapre’s November 2026 submission. The paper distinguishes nonnegative integer, signed integer and rational coefficients. For nonnegative integer coefficients the largest possible improvement is 1 − 1/(n+1) when all primes in the average exceed n. For rational coefficients the best agreement on the grid is preserved for every prime p > n², including randomized outputs. [Original submission and review status](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/267)

Archived software DOI [10.5281/zenodo.25657439](https://doi.org/10.5281/zenodo.25657439) · [Download the proof ZIP](https://zenodo.org/records/25657439/files/line-fitting-mod-prime.zip?download=1)

## Formal proofs

| File | What Lean checks |
| --- | --- |
| [LineFitting.lean](LineFitting.lean) | The best signed integer line hits one of the two points and an explicit modular line hits both for every odd modulus ≥ 3. Three modularly collinear grid points have zero integer determinant when the modulus exceeds n². |
| [GridIncidence.lean](GridIncidence.lean) | Every subset of the grid fits a single rational affine line exactly when it fits a single affine line modulo a prime p > n². The two systems attain the same agreement thresholds on every finite family with nonnegative weights. |
| [NonnegativeGap.lean](NonnegativeGap.lean) | A constant line loses at most 1 − 1/(n+1) in normalized agreement against any predicted outputs on a nonempty subset. The decreasing function on the full grid attains the gap when integer coefficients are nonnegative and p > n. |

Use Lean 4.36.0 and the pinned Mathlib dependency. From this directory run

    lake exe cache get
    lake build
    lake env leanchecker -v LineFitting
    lake env leanchecker -v GridIncidence
    lake env leanchecker -v NonnegativeGap
    python3 -I verify.py

The checker tests the two-point witness at every odd prime below 128, decreasing functions on nine grid sizes, and 54 small weighted rational instances. The proofs quantify over all the parameters in their statements.

Sarvesh Kapre directed the study. OpenAI Codex developed the arguments and computations and prepared the Lean companion. The source manuscript credits both in its PDF metadata. The [manifest](source.json) identifies the original files and the applicable [content](LICENSE-CONTENT) and [code](LICENSE-CODE) notices. To compile the original manuscript with its original typography, use the [AICR LaTeX classes at the submitted revision](https://github.com/sarveshkapre/crypto-conjura.github.io/tree/c44bfa2a21c972ae9fae21854aed82b8cbd4687d/latex/cls).
