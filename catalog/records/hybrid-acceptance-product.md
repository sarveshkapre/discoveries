# Acceptance under two public keys

Cryptography · 2026-12-15 · Exact probability

**Question.** What is the probability that a Cartesian product accepts one ciphertext under two different public keys drawn without conditioning?

**Result.** For mutually independent component keypair pairs the probability of existence is ∏oᵢ − ∏eᵢ. Here oᵢ measures acceptance overlap and eᵢ measures overlap with coincident public keys.

**Verification.** Finite models and counting proof. Efficient attainment needs complete witnesses in the actual interface. For tags (a,b,a XOR b) with independent fair bits the tag collision probability is 1/4, even though every pair is independent.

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
