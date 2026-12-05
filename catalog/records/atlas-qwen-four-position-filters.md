# Lag preferences in four-position Qwen filters

Language model measurement · 2026-11-22 · Computational experiment

**Question.** How is squared weight distributed across the four taps?

**Result.** Across 491,520 filters in 48 layers of the inspected checkpoint, query filters placed about 85% of their normalized squared weight on the current position. Key and value filters placed about 59% and 62% on the preceding position. These are weight statistics.

**Verification.** Published experiment.

**Method and credit.** Sarvesh Kapre reports the checkpoint-specific measurements in Model Atlas. Generalization to other checkpoints or prompts requires further experiments.

## Sources

- [Published experiment](<https://sarveshkapre.com/blogs/inside-local-models/>)
- [Model Atlas](<https://model-atlas.sarvesh-kapre.chatgpt.site/>)
