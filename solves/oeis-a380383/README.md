# The last even-district optimum is 342

Pontus von Brömssen proposed this cutoff in
[OEIS A380383](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380383.seq) on January 24, 2025.
His example is optimal. At 342 voters the minimum is 95 votes and
36 districts can attain it. **For every larger electorate, every
optimal district count is odd.**

As in [A380377](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380377.seq), there are two parties, all districts are
nonempty and their sizes differ by at most one. A strict district majority
wins the district. A tie helps neither party. To win overall the designated
party must win more districts than it loses. Write $a(n)$ for the minimum
total votes over all winning elections with $n$ voters.

## A lower bound specific to even district counts

Consider a winning election with $k$ districts, $V$ votes and $n$ voters.
Let $B$ be the number of districts won or tied. Then $B\ge b=\lfloor k/2\rfloor+1$.
Write the smaller allowed size as $d$, and put $v=\lfloor d/2\rfloor+1$.

- If $d=2v-1$, then $V\ge vb$ and
  $n+1+k\le 2vk+V-(v-1)b$. Indeed, for size $s$, vote total $x$,
  score $\sigma$ equal to 1, 0 or $-1$ for win, tie or loss, and
  nonloss indicator $p$, each district satisfies
  $s+\sigma+1\le 2v+x-(v-1)p$. Sum and use the positive score.
- If $d=2v-2$, then $v\ge2$, $n\le(2v-1)k$ and
  $V\ge(v-2)b+k+1$. This time $x\ge(v-2)p+1+\sigma$ in each district.

Now take $k=2m$. We claim that

$$4V-n-1\ge 2\sqrt n.$$

In the first case let $e=V-v(m+1)\ge0$. Then
$n\le m(4v-1)+e$ and $4V-n-1\ge m+4v-1+3e$.
The square of this last bound minus $4n$ is at least
$(m-(4v-1))^2+(6(m+4v-1)-4)e+9e^2\ge0$.
In the second case $4V-n-1\ge 2m+4v-5$. Its square minus $4n$ is at least
$(2m-3)^2+8(2v-1)(v-2)\ge0$.

## The endpoint

Von Brömssen's construction wins 18 districts of size nine with five votes
each, ties one district of size ten with five votes and loses 17 more
districts of size ten with zero votes. The even-count bound excludes 94
votes or fewer.

For odd $k=2m-1$, either pair of inequalities above implies
$mv\le V$ and $342\le 3mv-m-2v+V$. If $V\le94$, then $m+2v\le34$,
so $1\le v\le16$. For each such integer the two inequalities on $m$
are incompatible. `endpoint_bound` checks these 16 linear cases exactly.

## Strict improvement for every larger electorate

It suffices to exhibit a winning election with
$\max(0,4V-n-1)^2<4n$. This condition is preserved on reducing $V$.

Start with $u$ districts won by $v$ votes each in districts of size
$2v-1$, and $u-1$ losses in districts of size $2v$, with no supporters.
This costs $uv$ votes at capacity $C=4uv-u-2v$.

- For $C-u<n\le C$, remove one voter from each of $C-n$ losses.
- For $C<n\le C+u$, add one supporter in each of $n-C$ distinct wins.

**Finite range.** Starting at $s=343$, check a pair $(u,v)$ with positive
entries, $C-u<s\le C+u$, and a strict improvement at $s$ using
$uv+\max(0,s-C)$ votes. The same upper bound on votes works through
$\max(s,C)$, so a single inequality certifies that whole interval.
Resume at the next integer. There are 1,341 intervals, ending at 131,152.
Nine need the second construction. The code generating these pairs is
outside the trusted proof. Lean verifies every pair and every endpoint
by kernel reduction.

**Infinite range.** For $n\ge131072$, set $z=\lfloor\sqrt{2n}\rfloor$,
$s=z+3$, $D=s^2-2s-2n$ and $r=\lfloor\sqrt D\rfloor$.
The [rounding lemma from the limit proof](https://github.com/sunidhiashtekar/sarveshkapre-discoveries/blob/a326edcf495f2910fa31fc53be50bd99ad19e25f/solves/oeis-a380377/A380377.lean) gives
$4a(n)\le n+z+11+4r$ with $r^2\le4z+3$.
For clarity, take $t\le r$ largest with $t\equiv s\pmod4$, then
$u=(s+t)/2$ and $v=(s-t)/4$. The spare capacity is
$(D-t^2)/2<4t+8\le z/2<u$ so the first construction applies.
Here $z\ge512$. From $(r-40)^2\ge0$ we get $80r\le4z+1603$.
Thus $5\max(0,4a(n)-n-1)\le7z$. Squaring gives at most
$49z^2\le98n<100n$, proving the strict improvement.

## Reproduction and priority

In this directory run

```sh
lake exe cache get
sh reproduce.sh
python3 check_cutoff.py
```

[Lean](A380383.lean) uses actual lists of districts and proves
`LastEven.maximum`, including the finite verification and the unbounded
tail. The replay uses Lean 4.33.1 and the pinned Mathlib, prints the
axioms and runs `leanchecker`. The standalone file reuses the election
definitions and rounding argument of [PR #165](https://github.com/sarveshkapre/discoveries/pull/165).
It can be checked without merging that submission.

The Python program reconstructs the interval list and compares it
with the Lean data. It also checks the [fixed-district strategy](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380378.seq)
through 1,500 voters as a separate numerical cross-check.

Von Brömssen supplied the cutoff prediction and endpoint witness.
The distinct limit question in #165 concerns the cost as the electorate grows. Searches by OEIS identifiers, the value 342 and the
even-district condition on December 27, 2026 found no earlier proof.
Independent statement and priority review is pending. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the lower bound and certificate,
wrote the proof and checks, and ran them.

The original [pull request #166](https://github.com/sarveshkapre/discoveries/pull/166) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
