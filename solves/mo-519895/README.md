# Two indefinite forms with no simultaneous repeated eigenvalues

**No.** Even two real symmetric matrices of order three with identical simple spectra can fail to admit such a congruence.

[Tim Leach’s revised question](https://mathoverflow.net/questions/519895) of December 21, 2026 asks for a single invertible $M$ such that $M^TAM$ and $M^TBM$ each have a nonzero eigenvalue of multiplicity two. Each input must have two eigenvalues of the same sign. Leach [specifically mentions](https://mathoverflow.net/questions/519895/given-two-symmetric-invertible-matrices-is-it-possible-to-find-a-single-inverti#comment1357510_519895) indefinite $3\times3$ matrices. [Federico Poloni’s answer](https://mathoverflow.net/a/519896) is explicitly for the original version, before the sign condition.

## The counterexample

Take

$$
A=\begin{pmatrix}0&0&3\\0&2&-2\\3&-2&-4\end{pmatrix},
\qquad
B=\begin{pmatrix}0&0&3\\0&2&2\\3&2&-4\end{pmatrix}.
$$

Both characteristic polynomials are $(X+6)(X-1)(X-3)$. Thus the matrices are invertible and indefinite, and each has two **distinct** positive eigenvalues.

Suppose $M^TAM$ and $M^TBM$ have repeated nonzero eigenvalues $r$ and $s$, respectively. The eigenvalues may differ. Since the matrices are real symmetric, each of these eigenspaces has dimension at least two. In dimension three they intersect in a nonzero vector $v$. Setting $x=Mv$ and cancelling $M^T$ gives

$$
rBx=sAx.
$$

Writing $x=(x_1,x_2,x_3)^T$, the first row says $3(r-s)x_3=0$. If $r\ne s$, then $x_3=0$ and the second row forces $x_2=0$. If $r=s$, subtracting the matrices gives $4x_3=4x_2=0$ because $r\ne0$. Either way, $x$ lies on the first coordinate axis, where $x^TAx=0$. But

$$
0=x^TAx=v^T M^TAMv=r\lVert v\rVert^2\ne0.
$$

This contradiction also excludes multiplicity greater than two.

## Verification

Run from this directory with elan and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_pencil.py
```

The [Lean proof](MO519895.lean) uses the root multiplicity of the characteristic polynomial. In `SimultaneousCongruence`, the targets `symmetric`, `invertible` and `characteristic` check the inputs. `obstruction` quantifies over all invertible real $3\times3$ matrices. The passage from algebraic multiplicity to the dimension of the eigenspace uses Mathlib’s semisimplicity theorem for symmetric operators.

The script compiles with Lean 4.33.1 and [pinned Mathlib](lakefile.toml), prints all four axiom reports and replays the module with `leanchecker`. Each report lists only `propext`, `Classical.choice` and `Quot.sound`. A separate [integer check](check_pencil.py) verifies exact eigenvectors for the three roots and the polynomial identity $\det(B-tA)=-18(1-t)^3$ at four points, enough for a cubic. The Lean proof does not rely on this script.

## Credit and limits

Leach posed the [question and revisions](https://mathoverflow.net/posts/519895/revisions). Poloni gave the earlier obstruction. The [comment by dharr](https://mathoverflow.net/questions/519895/given-two-symmetric-invertible-matrices-is-it-possible-to-find-a-single-inverti#comment1357683_519895) suggests considering $A^{-1}B$. The new contribution proposed here is this explicit isospectral pair and the proof for the revised hypotheses. Searches of the discussion, related literature and public proof indexes on December 27, 2026 found no earlier resolution of the revised question. Independent verification of statement alignment and priority is welcome.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex selected the problem, constructed the matrices, developed the argument, wrote the Lean and Python files and ran the checks. This package contains original proof code. The linked [MathOverflow material](https://creativecommons.org/licenses/by-sa/4.0/) and Mathlib retain their upstream licenses.

The original [pull request #157](https://github.com/sarveshkapre/discoveries/pull/157) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
