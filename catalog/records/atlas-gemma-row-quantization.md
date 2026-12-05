# Quantization error, exact zeros and embedding neighbors

Language model measurement · 2026-11-22 · Computational experiment

**Question.** Does a higher exact-zero count imply larger rounding error in matched quantizations?

**Result.** On 512 matched rows from 16 Gemma 3 weight matrices, the six-bit format gave more exact zeros in every matrix and roughly one quarter of the typical rounding error of the four-bit format. Among 4,096 sampled ordinary token embeddings, 4,032 retained their nearest neighbor after compression.

**Verification.** Published experiment.

**Method and credit.** Sarvesh Kapre reports the checkpoint-specific measurements in Model Atlas. Generalization to other checkpoints or prompts requires further experiments.

## Sources

- [Published experiment](<https://sarveshkapre.com/blogs/inside-local-models/>)
- [Model Atlas](<https://model-atlas.sarvesh-kapre.chatgpt.site/>)
