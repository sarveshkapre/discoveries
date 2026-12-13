# Residual dependence and a 20/13 circle bound

Secret sharing · 2026-12-05 · Partial result

**Question.** Can a uniform improvement survive some residual dependence between recovery shares?

**Result.** Let A = X₆, D = X₄ and T = (X₀,X₁,X₃) in each relabeling, and let J be recoverable from either view given T. If all auxiliaries W obey I(W;A ∣ J,T) + I(W;D ∣ J,T) ≤ p I(W;A,D ∣ J,T) with the same p in [1,2], the mean share ratio is at least 8(p+1)/(6p+4). This is 20/13 at p = 3/2 and exceeds 50/33 for p < 16/9. The note also treats additive error.

**Verification.** Public argument under review. The public checker covers the integer coefficients. The auxiliary-variable arguments are in the linked note.

**Method and credit.** Herranz and Sáez posed the line–circle question. Thomas Julsgaard proved the 50/33 lower bound and the optimal linear ratio. Sarvesh Kapre directed the work on these conditional bounds and OpenAI Codex developed the arguments.

## Sources

- [GitHub submission](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/260>)
- [Original problem](<https://doi.org/10.1007/s10623-025-01651-7>)
- [Julsgaard’s manuscript](<https://doi.org/10.6084/m9.figshare.35151964.v2>)
- [Public proof note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/75430328bf6ccbcf9d04b0d5fc8ff760af80db18/c/0111/pdf/residual.pdf>)
- [Coefficient checker](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/75430328bf6ccbcf9d04b0d5fc8ff760af80db18/c/0111/lean/verify.py>)
