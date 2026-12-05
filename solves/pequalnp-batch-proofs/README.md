# Three PEqualNP proofs that landed in archive batches

The upstream archive incorporated three proofs from December 4. The individual GitHub pull requests closed with an empty merge date. For each, the exact Git blob matches in the submitted head, the named archive commit and the pinned main snapshot. The message on each archive commit names the pull request. [December 5 public main revision](https://github.com/open-goat/pequalnp-proofs/commit/51334438743c5da3bf1f8ef3c0e07b59bd32a9a6)

| Proof | Submitted PR | Archive | Git blob |
| --- | --- | --- | --- |
| [A 12-gate circuit for a six-input truth table](../../catalog/records/pnp-l-lib-17302.md) | [#172854](https://github.com/open-goat/pequalnp-proofs/pull/172854) | [8f8ede0ad](https://github.com/open-goat/pequalnp-proofs/commit/8f8ede0ad3de6ab90726cbbd66942184b988ecfa) | `402695fe220ed545cc5af0cd545d4cf1cc753567` |
| [Bethe–Hessian values on a 13-vertex graph](../../catalog/records/pnp-l-lib-17691.md) | [#173612](https://github.com/open-goat/pequalnp-proofs/pull/173612) | [edc9816c8](https://github.com/open-goat/pequalnp-proofs/commit/edc9816c81795b50e9dbf755d3fac9db468f68bd) | `fae67dc3b713dc5e4798fcbb59e0fc3e956dc934` |
| [Blue beads on a ten-bead ring](../../catalog/records/pnp-l-lib-19119.md) | [#175590](https://github.com/open-goat/pequalnp-proofs/pull/175590) | [62f3e6827](https://github.com/open-goat/pequalnp-proofs/commit/62f3e68272cf2d58663e65c28cc0acd6f8077789) | `a60a4b4af9015cefd3036a2effa32f89d46ce679` |

All 28 closed PEqualNP submissions in the local index were checked at their original paths. Three matched the submitted blob, two contained a different blob, and 23 paths were absent at the pinned main revision. A missing path or different blob does not establish what happened at other paths or in earlier history. The comparison tracks each pull request and its archive file separately.

Run `python3 -I -B check.py` from this directory. The checker reproduces the three finite mathematical statements using only the archived Lean text and verifies its Git blob identity. [28-path comparison](comparison.json) · [Mathematical replay](replay.txt)

## Lean replay

These three submitted files compile with Lean 4.36.0, and each compiled module passed leanchecker. The replay used [PEqualNP definitions at 7da7d816](https://github.com/open-goat/pequalnp-proofs/tree/7da7d81614b93ea808c11ac27f27136942fec385/lean) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In that checkout’s lean directory, build PEqualNP.Defs, then use its Lake environment to compile each archived file. For a kernel replay, compile the modules in a fresh directory, add it to LEAN_PATH, and run leanchecker -v followed by each module name. The graph theorem uses propext. The circuit and coloring theorems use propext, Classical.choice and Quot.sound.

- [L_lib_17302.lean](../../evidence/lean/files/402695fe220ed545cc5af0cd545d4cf1cc753567/L_lib_17302.lean)
- [L_lib_17691.lean](../../evidence/lean/files/fae67dc3b713dc5e4798fcbb59e0fc3e956dc934/L_lib_17691.lean)
- [L_lib_19119.lean](../../evidence/lean/files/a60a4b4af9015cefd3036a2effa32f89d46ce679/L_lib_19119.lean)

[Two-page reproducibility note](paper.pdf) · [Manuscript source](paper.tex)
