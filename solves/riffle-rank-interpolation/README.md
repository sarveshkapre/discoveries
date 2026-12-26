# Two-block riffle rank in characteristic zero

Let an alphabet have \(n\) symbols. In Benjamin Rossman’s two-block model, one term has the form \(A(a) C(b,c) D(b,d)\). Its factors may only use the displayed arguments. The target is one when \(a=b\) and \(c=d\), and zero on every other input.

For every field of characteristic zero and every fixed \(\varepsilon>0\), an exact decomposition exists with \(O_\varepsilon(n^{1+\varepsilon})\) terms. Fixing \(a=b\) gives an ordinary identity matrix on the remaining pair, so at least \(n\) terms are needed. The growth exponent is therefore one. A bound \(Cn\) with a single constant is still open in this work. [Rossman’s Question C.1](https://users.cs.duke.edu/~br148/riffle-rank.pdf) · [Kapre’s November 26 public note](https://github.com/sarveshkapre/pequalnp-proofs/blob/5321257113e55e1eeb7e022df967e53d3d17b5d0/notes/riffle-rank-characteristic-zero/README.md)

[Read the two-page paper](paper.pdf) · [LaTeX source](paper.tex)

Archived software DOI [10.5281/zenodo.25657388](https://doi.org/10.5281/zenodo.25657388) · [Download the proof ZIP](https://zenodo.org/records/25657388/files/riffle-rank-interpolation.zip?download=1)

## Reproduce the result

Run these commands from this directory with Lean’s elan toolchain manager, a C toolchain and Python 3.

    lake exe cache get
    lake build RiffleInterpolation
    lake env leanchecker -v PEqualNP.Defs.RiffleRank
    lake env leanchecker -v PackedRiffle
    lake env leanchecker -v PairBound
    lake env leanchecker -v Sphere
    python3 -I check_sphere.py

The [formal upper bound](proof/PairBound.lean) uses the [packed interpolation identity](proof/PackedRiffle.lean) and the upstream [definition of riffle rank](proof/PEqualNP/Defs/RiffleRank.lean). For each positive integer \(d\), the theorem supplies a constant \(K\) such that some exact width \(r\) satisfies \(r^d\le K n^{d+1}\) for all \(n\ge2\). Lean reports the axioms propext, Classical.choice and Quot.sound for this declaration.

The public note also gives a different construction using integer vectors of equal length. The [sphere lemma](proof/Sphere.lean) proves the separation step of that argument. The [Python checker](check_sphere.py) expands every entry of three resulting tensors over the rationals, checking 81, 1,296 and 16 entries respectively. The universal upper bound follows from the formal theorem and also has the separate written sphere proof.

Sarvesh Kapre posted the construction in the [research discussion](https://github.com/open-goat/pequalnp-proofs/discussions/26249#discussioncomment-19932132). Rossman posed the rank question. The thread also records tomatotomata’s proposal in positive characteristic using recovery codes. The pinned Lean sources, original checker and [Apache 2.0 license](LICENSE) are identified in the [source manifest](source.json).
