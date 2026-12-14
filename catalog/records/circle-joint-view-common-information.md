# A joint recovery view gives a 162/103 bound

Secret sharing · 2026-12-05 · Partial result

**Question.** How much must shares cost if a third seat shares complete common information with a pair of recovery seats?

**Result.** In every rotation and reflection, let T = (X₀, X₁, X₃). Suppose ((X₆,X₄),T) and (X₂,T) each determine a variable whose conditional entropy given T equals I(X₂;X₆,X₄ ∣ T). The submitted bound on the mean share entropy is 162H(S)/103. The two recovery seats themselves may have incomplete common information.

**Verification.** Public argument under review. The public checker covers the integer coefficients. The auxiliary-variable arguments are in the linked note.

**Method and credit.** Herranz and Sáez posed the line–circle question. Thomas Julsgaard proved the 50/33 lower bound and the optimal linear ratio. Sarvesh Kapre directed the work on these conditional bounds and OpenAI Codex developed the arguments.

## Sources

- [GitHub submission](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/260>)
- [Original problem](<https://doi.org/10.1007/s10623-025-01651-7>)
- [Julsgaard’s manuscript](<https://doi.org/10.6084/m9.figshare.35151964.v2>)
- [Public proof note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/75430328bf6ccbcf9d04b0d5fc8ff760af80db18/c/0111/pdf/common.pdf>)
- [Coefficient checker](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/75430328bf6ccbcf9d04b0d5fc8ff760af80db18/c/0111/lean/verify.py>)
