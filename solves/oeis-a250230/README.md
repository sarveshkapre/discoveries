# Counting four entries with signed cubic steps

[R. H. Hardin’s A250230](https://oeis.org/A250230) (November 14, 2014)
asks for the number $a(n)$ of words $(a,b,c,d)$ over $\{0,\ldots,n\}$ for which
some independent choices of signs give

$$\pm(b-a)^3\pm(c-b)^3\pm(d-c)^3=0.$$

Count each word once. The [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A250/A250230.seq)
lists two empirical formulas, a recurrence and an empirical generating function
due to Colin Barker (November 12, 2018). All hold. For $n\ge1$,

$$2a(n)=9n^2+8n+2-3(n\bmod 2).$$

## Why a repeated letter is forced

Absorb the signs into the differences, since cubing is odd. With three
nonzero steps we would have a solution of $x^3+y^3=(-z)^3$ in nonzero
integers, contradicting Fermat’s theorem for exponent three. With one
zero step the other two must have the same magnitude, and conversely
this condition suffices. Two zero steps force three.

There are $n+1$ constant words. Every other qualifying word has exactly
one pair of equal neighbors. Remove one copy to obtain $(x,y,z)$ with
$x\ne y$ and $|x-y|=|y-z|$. The original word is recovered by doubling
one of the three positions, with three distinct results. Two disjoint
types of triples remain.

* **Return.** If $z=x$, choose $x$ and then $y\ne x$ in $n(n+1)$ ways.
* **Progression.** If $z\ne x$, the midpoint $y=(x+z)/2$ is forced.
  Choose distinct ordered endpoints of equal parity. Among the letters
  there are $E=\lfloor n/2\rfloor+1$ evens and $O=\lfloor(n+1)/2\rfloor$ odds.
  This gives $E(E-1)+O(O-1)$ choices, all with a valid midpoint.

Thus $a(n)=n+1+3[n(n+1)+E(E-1)+O(O-1)]$, which simplifies to the stated
formula for either parity. The quadratic and the period-two correction
are both annihilated by $(1-X)^2(1-X^2)$ acting by backwards shifts.
Consequently $a(n)=2a(n-1)-2a(n-3)+a(n-4)$ for $n\ge5$. The series
starts at one, so its constant coefficient is zero even though the
singleton alphabet has one word. The first four counts $8,27,52,89$
supply the boundary terms, giving

$$(1-X)^3(1+X)\sum_{n\ge1}a(n)X^n=8X+11X^2-2X^3+X^4.$$

## Scope and earlier work

This settles row three of [A250229](https://oeis.org/A250229) only.
[Sequencelib’s synthetic program](https://github.com/provables/sequencelib/blob/dfb06c18bba196b5aa5bcb3725fe9d201fb9a61a/Sequencelib/Synthetic/A250/A250230.lean)
credits Gauthier and Urban and Lean translators Moreira and Stubbs. It
produces terms without a proof relating them to the bounded words.
Mathlib supplies [Fermat’s theorem for cubes](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/FLT/Three.lean).
The counting bijections are the part proved here. The series shift lemma
is shared with [the diagonal-distance package](https://github.com/sarveshkapre/discoveries/pull/186).

Searches on December 28, 2026 for both sequence IDs, “cubes of adjacent
differences”, Hardin, signed arrays and Fermat across OEIS, GitHub, the
web, Crossref and DataCite found no earlier proof of this count. Historical
priority and independent review remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed and formalized the argument, wrote
the check and prepared the exposition.

## Replay

From this directory with Lean via elan and Python 3 installed, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_cubes.py
```

The Lean 4.33.1 replay checks `CubicSteps.signed_iff`, `count`, `recurrence`
and `series` from the sign predicate and actual finite word set. It reports
only `propext`, `Classical.choice` and `Quot.sound` and runs `leanchecker`.
The separate program evaluates the original sign condition on 194,481
words over $0,\ldots,20$. To check the formula against all 145 published
rows, download [Hardin’s table](https://oeis.org/A250230/b250230.txt)
and run `python3 check_cubes.py b250230.txt`. Both checks passed. These
finite comparisons test the interpretation and indexing.

The original [pull request #190](https://github.com/sarveshkapre/discoveries/pull/190) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
