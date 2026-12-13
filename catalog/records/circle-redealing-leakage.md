# Secret leakage required near the 50/33 endpoint

Secret sharing · 2026-12-05 · Partial result

**Question.** How much information must conditional re-deals reveal if unrestricted schemes approach the lower endpoint?

**Result.** In each relabeling, draw fresh copies of X₅ given (X₆,X₄,T), where T = (X₀,X₁,X₃). Along a sequence whose largest-share ratio approaches 50/33, the normalized average information about S that one copy reveals given (X₂,T) has limit inferior at least 7/33. After four conditionally independent copies every accumulation point is in [16/33,17/33]. Whether such a sequence exists remains open.

**Verification.** Public argument under review. The public checker covers the integer coefficients. The auxiliary-variable arguments are in the linked note.

**Method and credit.** Herranz and Sáez posed the line–circle question. Thomas Julsgaard proved the 50/33 lower bound and the optimal linear ratio. Sarvesh Kapre directed the work on these conditional bounds and OpenAI Codex developed the arguments.

## Sources

- [GitHub submission](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/260>)
- [Original problem](<https://doi.org/10.1007/s10623-025-01651-7>)
- [Julsgaard’s manuscript](<https://doi.org/10.6084/m9.figshare.35151964.v2>)
- [Public proof note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/75430328bf6ccbcf9d04b0d5fc8ff760af80db18/c/0111/pdf/leakage.pdf>)
- [Coefficient checker](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/75430328bf6ccbcf9d04b0d5fc8ff760af80db18/c/0111/lean/verify.py>)
