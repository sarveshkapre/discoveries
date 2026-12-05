# Answer formatting and next-token scores

Language model measurement · 2026-11-22 · Computational experiment

**Question.** How sensitive is a factual next-token score to the position where the model is asked to continue?

**Result.** After a plain answer cue, Gemma 4 12B assigned 97.59% to a line break. A chat-formatted sentence starter put the Paris token first at 99.20%. On Qwen 3.8 27B, supplying the model’s preferred Markdown opening raised the next-token score for Paris from about 3% to above 99.99%. The Gemma comparison changes both template and cue.

**Verification.** Published experiment.

**Method and credit.** Sarvesh Kapre reports the checkpoint-specific measurements in Model Atlas. Generalization to other checkpoints or prompts requires further experiments.

## Sources

- [Published experiment](<https://sarveshkapre.com/blogs/inside-local-models/>)
- [Model Atlas](<https://model-atlas.sarvesh-kapre.chatgpt.site/>)
