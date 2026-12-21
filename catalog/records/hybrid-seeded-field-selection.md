# Selecting ciphertext fields under seed exposure

Cryptography · 2026-12-15 · Conditional separation

**Question.** Which fixed selections guarantee key-to-ciphertext binding from standalone assumptions when honest generation reveals the master seed?

**Result.** For n ≥ 2, including all ciphertexts injectively gives collision extraction with coefficient one. For each proper selection there exist jointly designed ingredients that preserve standalone security under the stated assumptions and fail same-key binding with probability one.

**Verification.** Written proof and finite models. The class permits component algorithms to use the public expander. An additional commitment to the missing fields changes the question.

**Method and credit.** Krämer, Struck and Weishäupl study field selection. Connolly and coauthors, Stebila and Steckel, and the CFRG editors analyze binding and the distinction between expanded and seed formats. The example here uses abstract, jointly designed ingredients. Sarvesh Kapre directed the work. OpenAI Codex developed arguments, wrote code, ran checks and drafted the preprint.

**In this archive.** [Binding in hybrid key encapsulation with an exposed seed](<../../solves/hybrid-binding-composition/>)

## Sources

- [Krämer, Struck and Weishäupl on combined KEMs](<https://eprint.iacr.org/2025/1416>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/db8b843c1b6868b3ad178a65184fd56422feec9a/solves/hybrid-binding-composition/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/31149437731714de308924ff0d0a117ea309107b/solves/hybrid-binding-composition>)
- [Connolly et al. on binding](<https://eprint.iacr.org/2025/1397>)
- [CFRG editor draft, Section 6.4.2](<https://cfrg.github.io/draft-irtf-cfrg-hybrid-kems/rglc-fixes/draft-irtf-cfrg-hybrid-kems.html>)
- [Analysis by Stebila and Steckel](<https://github.com/ProofFrog/examples/blob/main/applications/cfrg-hybrid-kems/REPORT-CFRG-20260722.md>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268780>)
