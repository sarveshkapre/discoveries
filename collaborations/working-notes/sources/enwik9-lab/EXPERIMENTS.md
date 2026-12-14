# enwik9 compression experiments

## Baseline

The November 29, 2026 [Large Text Compression Benchmark](https://www.mattmahoney.net/dc/text.html) ranks Ex-Girlfriend 2.0 first at 88,983,124 bytes. [Scoring rules](https://www.mattmahoney.net/dc/textrules.html) charge the compressed file and all required decoder assets. The public [v2.0 release](https://github.com/rlanday/ex-girlfriend/releases/tag/v2.0) points to commit 3748576. The archive and source tarball match the release SHA-256 digests, respectively `0b65bc79917f84b78f4974a2dc94d4d4c3fc6c0c53234bdcb6c282db802635a3` and `ef635459bba7a19b9582266d4b5a20451798891aa631a5e78b388fe93b1aedfa`. Upstream reports 198,577 decoder bytes, 3,744,629 weight bytes, 85,039,910 payload bytes, and an 8-byte trailer.

Local host is macOS 26.6.2 on a 10-core Apple M4 with 24 GB RAM. Upstream reports approximately 95 hours per direction and 24.3 GiB peak on an x86-64 Linux machine. All local probes below are preliminary unless they have passed a full offline decode and byte comparison.

## Initial experiments, ordered by cost

| Experiment | Mechanism | Break-even in scored bytes | Cheapest falsification |
|---|---|---|---|
| Repack unchanged weights | Recover residual repetition in the stored representation while preserving every weight byte. | Reduction must exceed all new decoder, framing and model bytes. | Measure gzip, xz, Brotli and Zstandard on the exact weight container and check reconstruction. |
| Recode exposed weight fields | Exploit any remaining redundancy in directly stored fields using reversible, field-specific transforms. | Net compressed savings must exceed field boundaries and unpacker bytes. | Inspect format and score individual sections before writing a full decoder. |
| Specialize the decoder | Compile out disabled research switches and simplify code while freezing shipped predictions. | Any reduction of the packed 198,577-byte decoder wins if required assets and payload are unchanged. | Find which switches survive release compilation, build paired candidates, and compare packed stubs. |
| Correct a frequent prediction failure | Learn a correction using context shared by encoder and decoder. | A 1,000-byte increment requires over 8,000 saved payload bits. | Measure costs for one context at early and late stream positions and compare a causal predictor against its baseline. |
| Change weight precision | Move bits from weight rows with low measured coding sensitivity to more valuable rows or remove them. | Saved weight bytes must exceed additional payload and loader bytes. | Inspect current bit allocation and perturb one group on a matched coding trace before training. |

The official input passed both SHA-1 `2996e86fb978f93cca8f566cc56998923e7fe581` (benchmark) and SHA-256 `159b85351e5f76e60cbe32e04c677847a9ecba3adc79addab6f4c6c7aa3744bc` (v2.0). Each of the four whole-weight container controls round-tripped exactly and expanded the file. See [weight-control.json](results/weight-control.json).

**Prefix compression experiment.** A self-extractor can contain an initially compressible program header and startup code followed by highly compressed bytes. For a useful lossless format, a general byte compressor applied to the opening segment must save more than the method selector, framing and zipped source of the additional decoder. Sweep prefix sizes on the real baseline, measure a few normal codecs, and retain a candidate only after it reconstitutes all 88,983,124 input bytes. This can run on the Mac before the expensive Wikipedia decode.
