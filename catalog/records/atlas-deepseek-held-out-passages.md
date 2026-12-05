# DeepSeek channel ablation across held-out passages

Language model measurement · 2026-11-22 · Computational experiment

**Question.** Does removing a channel throughout a passage change predictive loss?

**Result.** Across 16 held-out passages, removing channel 3010 gave the largest perplexity increase among the 21 channels compared. On eight Federal Register passages the increase was 7.47%. On eight AI-written stories it decreased by 0.35%. The interval for the pooled mean loss change includes zero.

**Verification.** Published experiment.

**Method and credit.** Sarvesh Kapre reports the checkpoint-specific measurements in Model Atlas. Generalization to other checkpoints or prompts requires further experiments.

## Sources

- [Published experiment](<https://sarveshkapre.com/blogs/inside-local-models/>)
- [Model Atlas](<https://model-atlas.sarvesh-kapre.chatgpt.site/>)
- [Measurement table](<https://sarveshkapre.com/media/inside-local-models/passage-scores.csv>)
