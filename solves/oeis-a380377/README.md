# The second-order cost of winning balanced districts

Pontus von Brömssen [asked in A380377](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380377.seq) on January 24, 2025
whether the normalized excess above one quarter of the electorate has a
limit, estimating it at 0.3538. Its exact value is

$$\lim_{n\to\infty}\frac{a(n)-n/4}{\sqrt n}=\frac{\sqrt 2}{4}=0.35355339\ldots.$$

There are two parties and $n$ voters. All districts are nonempty and
sizes differ by at most one. Each strict district majority earns one
district. A tie earns neither party a district. The designated party
must win more districts than its opponent. Minimize its total votes over
all such elections, including the choice of the number of districts.

The [formal proof](A380377.lean) gives the stronger bounds

$$\sqrt{2n}\ \le\ 4a(n)-n\ \le\ \sqrt{2n}+11+16\sqrt{\sqrt n}.$$

The lower bound holds for all $n\ge1$. The upper bound holds for
$n\ge131072$, a convenient cutoff for the construction.

## Lower bound, including ties

Let there be $k$ districts of sizes $d$ or $d+1$, with $d\ge1$.
For a district with size $m$ and $v$ supporters let $\sigma$ be
$1,0,-1$ for a win, tie or loss. Then

$$8v-2m\ge 1+(2d+3)\sigma.$$

For a win use $2v\ge m+1$. For a tie the left side is $2m$.
For a loss use $v\ge0$ and $m\le d+1$.
Summing over the districts and using the positive integer margin gives

$$8V-2n\ge k+2d+3\ge 2\sqrt{2k(d+1)}\ge 2\sqrt{2n}.$$

Here $V$ is the total number of supporters. A single district with all
voters supporting the designated party shows that the minimum exists.

## Upper bound by rounding a difference

Win $u$ districts of size $2v-1$ with $v$ votes each and lose $u-1$
districts of size $2v$ with zero votes. This costs $uv$ votes. The
capacity is $4uv-u-2v$. We may remove one voter from each of any $g<u$
losing districts without changing the outcome or losing balance.

The trick is to fix $s=u+2v$ first and then round $t=u-2v$. Since
$8uv=s^2-t^2$, rounding $t$ changes the capacity by order $t$, which
can be made much smaller than $\sqrt n$. Take

$$z=\lfloor\sqrt{2n}\rfloor,\qquad s=z+3,\qquad D=s^2-2s-2n,\qquad r=\lfloor\sqrt D\rfloor.$$

From $z^2\le2n<(z+1)^2$ we get $2z\le D\le4z+3$.
For $z\ge512$, we have $r\ge4$ and $8r+16\le z$. For the latter,
$64r\le r^2+1024\le4z+1027$ suffices.

Take the largest $t\le r$ congruent to $s$ modulo four. Thus
$0\le t\le r<t+4$. The integers $v=(s-t)/4$ and $u=(s+t)/2$
are positive. The excess capacity is

$$g=4uv-s-n=(D-t^2)/2.$$

Since $t^2\le D<(t+4)^2$, we get
$0\le g<4t+8\le z/2<u$. Removing $g$ voters as above gives **exactly**
$n$ voters and $4uv-n=s+g\le z+11+4r$.
Finally $r\le4\sqrt{\sqrt n}$ follows from $r^2\le4z+3$ and $n\ge1$.
Divide the two bounds by $4\sqrt n$ to obtain the limit.

## Verification and scope

From this directory with Lean 4.33.1 and the pinned Mathlib, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_votes.py
```

`BalancedVote.feasible` describes lists of district sizes and support
counts. `attained` justifies the minimum. `lower`, `construction` and
`upper` lead to `BalancedVote.limit`, with no fixed-district optimality
assumption. The script prints axioms and replays the module with `leanchecker`.

The independent Python check optimizes by district margin for every
$k$ through 50 voters and tests 10,285 large constructions. With an optional
local copy of the [published table](https://oeis.org/A380377/b380377.txt),
`python3 check_votes.py b380377.txt` also checks the fixed-$k$ method of
[A380378](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380378.seq) against all 10,000 entries. The file checked on
December 27, 2026 had SHA-256
`fb0bdb0bf45b8b48f70428ab0489f27c72dc1c3657afbf7b8d8e6567567e95d3`.

Don Reble and N. J. A. Sloane's [A341721](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A341/A341721.seq) concerns exactly
equal districts, where the permitted sizes depend on divisors of $n$.
Von Brömssen gave a strategy for a fixed number of balanced districts
in A380378. The argument here optimizes asymptotically over that number.
Searches on December 27, 2026 for these identifiers, the estimated limit,
balanced district sizes and the minimum-vote question located no earlier
proof of the limit. Priority remains subject to independent review.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the argument,
formalized it, wrote the exposition and verification program, and ran the checks.

The original [pull request #165](https://github.com/sarveshkapre/discoveries/pull/165) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
