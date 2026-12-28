# Four heights, one recurrence

Clark Kimberling’s empirical recurrence for the walks of
[OEIS A247321](https://oeis.org/A247321) (September 13, 2014) and
[A247352](https://oeis.org/A247352) (September 15, 2014) holds for **any**
set of allowed endpoints. Several associated initial terms and generating
functions disagree across entries. The table below resolves these discrepancies.

A path starts at $(0,i)$, takes $n\ge 0$ steps in $\{(1,-1),(1,1),(1,2)\}$
and stays between heights 0 and 3 inclusive. Count it once if its last height
lies in a fixed set $B$. Let $v_n(i)$ be this count. For every $n\ge 0$,

$$v_{n+4}(i)=3v_{n+2}(i)+2v_{n+1}(i)-v_n(i).$$

## Proof

The zero-step vector is the indicator of $B$. Partition paths by their first
step. With the four entries ordered by starting height, this gives
$v_{n+1}=T v_n$ where

$$T(a,b,c,d)=(b+c,\ a+c+d,\ b+d,\ c).$$

The first and last coordinates account for the boundary restrictions.
Substitution gives $T^4=3T^2+2T-I$ on every integer vector. Apply the identity
to $v_n$. For a fixed starting height let $(a,b,c,d)$ be the first four
counts. Multiplying the ordinary generating series by
$Q=1-3x^2-2x^3+x^4$ cancels all terms of degree at least four and leaves
$a+bx+(c-3a)x^2+(d-3b-2a)x^3$. As $Q(0)=1$, this specifies the series uniquely.

| Start | End | Counts at lengths 0, 1, 2, 3 | Numerator over $Q$ |
|---|---|---|---|
| 0 | 0 | 1, 0, 1, 1 | $1-2x^2-x^3$ |
| 0 | 1 | 0, 1, 1, 2 | $x+x^2-x^3$ |
| 0 | 2 | 0, 1, 1, 4 | $x+x^2+x^3$ |
| 0 | 3 | 0, 0, 2, 2 | $2x^2+2x^3$ |
| 0 | any | 1, 2, 5, 9 | $1+2x+2x^2+x^3$ |
| 1 | 0 | 0, 1, 0, 2 | $x-x^3$ |
| 1 | 1 | 1, 0, 2, 2 | $1-x^2$ |
| 1 | 2 | 0, 1, 2, 3 | $x+2x^2$ |
| 1 | 3 | 0, 1, 1, 4 | $x+x^2+x^3$ |
| 1 | any | 1, 3, 5, 11 | $1+3x+2x^2$ |

## Source comparison

The OEIS snapshots for start 0 are [247321](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247321.seq), [247322](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247322.seq), [247323](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247323.seq), [247325](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247325.seq), [247326](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247326.seq).
Those for start 1 are [247352](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247352.seq), [247353](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247353.seq), [247354](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247354.seq), [247355](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247355.seq).
They contain the empirical recurrence and, between them, the correct
numerators as well as conflicting versions. The differences are as follows.

- A247321 row 3 lists initial terms ending in 1, 1. The two walks at length two visit heights 1 and 2 respectively before reaching 3. A247326 gives the right sequence but its numerator loses one $x^3$.
- A247323 has $+2x^2$ in the numerator. The negative sign in A247321 row 0 is correct.
- A247352 row 1 has a zero at length two in its initial-term list. There are two returns, via 0 and via 2. The A247355 numerator needs $2x^2$ in place of $2x^3$, as already displayed in A247352.
- The last summand in the A247353 decomposition should be A247325$(n)$, since A247321 is a flattened table. Reversing the order of the heights and replacing each $h$ by $3-h$ preserves the steps and sends a path from 1 to 3 to one from 0 to 2. The other three summands count endpoints 0, 1 and 2 respectively, since an extra step ending at 0 must come from 1.

## Verification and attribution

Run from this directory with Lean 4.33.1, the pinned Mathlib and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_walks.py
```

[Lean](A247321.lean) counts valid tuples of heights. `FourLevels.recurrence`
covers all endpoint predicates. `from_zero` and `from_one` check the ten
initial vectors. `generating_function` proves the coefficient identity at
each degree. The script checks axioms and replays the module with
`leanchecker`. The comparison of the entries and the reversal argument
are written here. The Python check independently enumerates signed step
strings through length 11 for all four starts.

Kimberling supplied the sequences and empirical laws. The transfer method
is standard. A later comparison on December 28, 2026 supersedes the original search conclusion. The Prizmic collection gives the two bounded-walk recurrences. The proof here also treats general endpoint predicates.

[Earlier bounded-walk proof](https://github.com/markprizmic1-source/oeis-conjecture-proofs/commit/6e218429cb6df70dbd8c949a2c383fea6668846c)

The scope is the joint
recurrence and source reconciliation. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research.
OpenAI Codex developed the proof, adapted the tuple splitting argument from
[PR #156](https://github.com/sarveshkapre/discoveries/pull/156), wrote the
code and exposition, and ran the checks. Independent review is pending.

The original [pull request #162](https://github.com/sarveshkapre/discoveries/pull/162) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
