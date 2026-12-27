# A copy theorem for 104 circuit budgets

Circuit complexity · 2026-11-26 · Research result

**Question.** What does duplicating a row or column cost in the table-circuit model?

**Result.** A Lean-checked copy theorem gives exact minima for 104 posted table instances, each one gate above its proposed budget.

**Verification.** Documented.

**No earlier match for this finding.** Bolitow and Zigler already had individual bounds, including L-meta-20937. Earlier deletion arguments supply one direction. The general equality is counted once. The instances are applications, some already known. [Literature review](<../../PRIORITY.md#pnp-guide-copy-census>) · [Original question](<https://sarveshkapre.com/projects/p-vs-np/one-proof-for-104-tables/>) · [Bolitow](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19928311>) · [Zigler](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19929108>) · [Duplicate deletion](<https://github.com/open-goat/pequalnp-proofs/pull/14259>) · [Copy theorem](<https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits/proofs/CircuitCopies.lean>)

**AI assistance.** The catalog has no result-specific disclosure.

**In this archive.** [Exact gate counts for table circuits](<../../solves/table-circuits/>)

## Sources

- [Research guide](<https://sarveshkapre.com/projects/p-vs-np/one-proof-for-104-tables/>)
- [Copy theorem, prior work and replay](<https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits/README.md>)
- [The general copy theorem in Lean](<https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits/proofs/CircuitCopies.lean>)
- [All 104 exact minima in Lean](<https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits/proofs/CopyDeskCensus.lean>)
- [The 104 instance statements](<https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits/data/desk-statements.json>)
