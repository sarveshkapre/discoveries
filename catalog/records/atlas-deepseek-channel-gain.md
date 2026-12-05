# Single-channel matrix and activation ablations

Language model measurement · 2026-11-22 · Computational experiment

**Question.** Does the largest learned gain identify the channel with the largest effect?

**Result.** In the inspected DeepSeek layer, zeroing channel 2276 reduced the largest response of the measured linear map by 3.98%, below the preregistered 30% prediction. Removing channel 3010 reduced it by 59.90%. All 420 single-position checks preserved the top next token.

**Verification.** Published experiment.

**Method and credit.** Sarvesh Kapre reports the checkpoint-specific measurements in Model Atlas. Generalization to other checkpoints or prompts requires further experiments.

## Sources

- [Published experiment](<https://sarveshkapre.com/blogs/inside-local-models/>)
- [Model Atlas](<https://model-atlas.sarvesh-kapre.chatgpt.site/>)
