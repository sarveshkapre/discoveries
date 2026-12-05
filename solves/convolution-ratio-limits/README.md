# Two ratio limits for inverse sequences

Clark Kimberling asked whether successive terms in two integer sequences have a limiting ratio. The inputs are the positive nonprimes, starting at 1, and the binary Thue–Morse sequence, starting at index 1. In each case, take the reciprocal of the ordinary generating function. A shared weighted convolution argument proves convergence for the coefficients of both reciprocals.

| Input | Strict bounds on the limiting ratio | Theorem and public record |
| --- | --- | --- |
| [Positive nonprimes](https://oeis.org/A225127) | −2.4633754095588890 to −2.4633754095588889 | [Lean](A225127.lean) · [claim record](../../catalog/records/lts-a225127.md) |
| [Shifted Thue–Morse](https://oeis.org/A225132) | −1.405177106053 to −1.405177106052 | [Lean](A225132.lean) · [claim record](../../catalog/records/lts-a225132.md) |

The two upstream formal proofs were merged in [PR 75158](https://github.com/lefttosolve2/open-math-agents/pull/75158) and [PR 48306](https://github.com/lefttosolve2/open-math-agents/pull/48306). The nonprime claim's [review record](https://lefttosolve.com/p/oeis-a225127) distinguishes the checked Lean statement from verification against the source problem. For Thue–Morse, [joaquimmj's earlier computer-assisted argument](https://github.com/joaquimmj/oeis-conjectures/blob/65be9d39647dfae237642e24d2d2b479f9aa4331/conjectures/A225132/proof.md) uses the argument principle to isolate the dominant pole. This formalization derives the ratio through a real-variable estimate shared by the two series. Sarvesh Kapre directed the research, with Codex assistance on the proofs, implementation and exposition.

[Research paper](paper.pdf) · [TeX source](paper.tex) · [Verification results](verification.txt)

## Reproduce the results

Use the pinned Lean toolchain and run these commands in this directory. The checker uses standard-library Python 3.10 or newer.

```sh
lake exe cache get
lake build
for file in A*.lean; do
  lake env leanchecker -v "${file%.lean}" || exit 1
done
python3 -IB check.py
```

[The shared convolution bound](A225132Convolution.lean) controls the inverse after removing the simple geometric factor. [The arithmetic checker](check.py) generates both input sequences, reproduces ten published inverse coefficients for each and verifies the rational inequalities used for the two limiting ratios.
