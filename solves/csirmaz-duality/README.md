# Duality can increase the complexity of perfect secret sharing

Sarvesh Kapre · 5 December 2026

Submitted to [Designs, Codes and Cryptography](https://link.springer.com/journal/10623) on December 5, 2026. The technical check was in progress that day.

Csirmaz’s Conjecture 1 asks whether the optimal information ratio of a perfect secret-sharing access structure equals that of its dual. The [paper](paper.pdf) constructs a connected access structure on 175 participants. Its infimum is 1, and the infimum for its dual is at least 1926/1925. Both use exact privacy and exact reconstruction. The argument leaves open whether the first infimum is attained and the exact value of the second infimum. Conjecture 2 on ideality remains open.

[Original conjecture, §2.6](https://arxiv.org/abs/1909.13663) · [Prior statistical separation](https://eprint.iacr.org/2025/368) · [Editable manuscript](paper.tex) · [Edition and toolchain pins](source.json)

## Replay the Lean proof

Use Lean 4.33.1 and an already built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`, with the transitive dependencies recorded in its Lake manifest. Use Python 3.9 or later. From the directory containing this README, run

```sh
python3 -I -B formal/replay.py --toolchain /path/to/lean-4.33.1 --mathlib /path/to/built/mathlib --jobs 4
```

The script checks the hashes of the 64 local Lean sources, starts in an empty build directory and runs `leanchecker` on each compiled module. Mathlib and the compiler are reused. The final two declarations use `propext`, `Classical.choice` and `Quot.sound`. [Source hashes](formal/SHA256SUMS) · [Replay output](formal/replay.log)

[RefereeBridge.lean](formal/src/RefereeBridge.lean) defines the set of maximum share-to-secret entropy ratios over operationally perfect schemes. [RefereeDual.lean](formal/src/RefereeDual.lean) supplies a finite perfect dual scheme and proves the two infimum statements. Its hypothesis-free declaration `CsirmazAudit.Referee.csirmaz_connected_strict_separation` includes connectedness and a strict inequality.

The two geometry files in `formal/src/MathlibExt/` retain their upstream headers. [ATLAS source revision](https://github.com/Deicyde/atlas-lean/tree/035e1808ca0c8983682b74153a02628d616d77ce) · [Upstream license](formal/ATLAS-LICENSE)

The research-process disclosure in the manuscript describes the contributions of ChatGPT and OpenAI Codex to the construction, mathematical proof, Lean code and writing. Independent specialist review is pending.
