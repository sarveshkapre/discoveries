# Quantization replay on unused DeepSeek output rows

Language model measurement · 2026-11-22 · Computational experiment

**Question.** Where did the identical output rows in a quantized file arise?

**Result.** The 265 unused output rows had eleven distinct patterns in the reference and three in the local quantized file. Replaying the quantization reproduced all 265 local rows byte for byte.

**Verification.** Published experiment.

**Method and credit.** Sarvesh Kapre reports the checkpoint-specific measurements in Model Atlas. Generalization to other checkpoints or prompts requires further experiments.

## Sources

- [Published experiment](<https://sarveshkapre.com/blogs/inside-local-models/>)
- [Model Atlas](<https://model-atlas.sarvesh-kapre.chatgpt.site/>)
