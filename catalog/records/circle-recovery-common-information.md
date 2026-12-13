# Complete common information between two recovery shares

Secret sharing · 2026-12-05 · Partial result

**Question.** When is the eight-for-five cost also sharp for nonlinear seven-seat schemes?

**Result.** For each rotation and reflection set A = X₆, D = X₄ and T = (X₀, X₁, X₃). Suppose a variable is recoverable separately from (A,T) and (D,T) and has conditional entropy I(A;D ∣ T) given T. The mean share entropy is at least 8H(S)/5. An eight-for-five linear scheme attains equality.

**Verification.** Public argument under review. The public checker covers the integer coefficients. The auxiliary-variable arguments are in the linked note.

**Method and credit.** Herranz and Sáez posed the line–circle question. Thomas Julsgaard proved the 50/33 lower bound and the optimal linear ratio. Sarvesh Kapre directed the work on these conditional bounds and OpenAI Codex developed the arguments.

## Sources

- [GitHub submission](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/260>)
- [Original problem](<https://doi.org/10.1007/s10623-025-01651-7>)
- [Julsgaard’s manuscript](<https://doi.org/10.6084/m9.figshare.35151964.v2>)
- [Public proof note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/75430328bf6ccbcf9d04b0d5fc8ff760af80db18/c/0111/pdf/common.pdf>)
- [Coefficient checker](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/75430328bf6ccbcf9d04b0d5fc8ff760af80db18/c/0111/lean/verify.py>)
