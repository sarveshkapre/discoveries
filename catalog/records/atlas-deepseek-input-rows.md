# Initialization replay on unused DeepSeek input rows

Language model measurement · 2026-11-22 · Computational experiment

**Question.** Does an existing initialization recipe reproduce the unused embedding rows?

**Result.** The Qwen3-8B recipe documented by Bojie Li reproduced 1,081,344 reference values across 264 unused input rows, including 52 held back. Quantization reproduced 232 of the local rows byte for byte. Several training histories are consistent with this observation.

**Verification.** Published experiment.

**Method and credit.** Sarvesh Kapre reports the checkpoint-specific measurements in Model Atlas. Generalization to other checkpoints or prompts requires further experiments.

## Sources

- [Published experiment](<https://sarveshkapre.com/blogs/inside-local-models/>)
- [Model Atlas](<https://model-atlas.sarvesh-kapre.chatgpt.site/>)
- [Bojie Li’s initialization recipe](<https://github.com/bojieli/checkpoint-forensics/blob/cc35c89a32d6c7875f024a45cce865a37839ab13/results/unresolved/qwen2/cpu_Qwen3-8B.json>)
