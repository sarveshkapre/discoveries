# Two different limits for the Recamán stopping time

[Kevin J. Gomez’s A308419](https://oeis.org/A308419) (May 25, 2019)
suggests that the stopping time grows like $\sqrt{2n}$. As an asymptotic
equivalence this is false. Put $T_m=m(m+1)/2$. We prove

| Start $n$ | First failed step $a(n)$ | Range |
| --- | --- | --- |
| $T_m+1$ | $m+6$ | $m\ge13$ |
| $T_m+r$, $r=m-1,m,m+1$ | $3m-3$ | $m\ge4$ |

In particular, $a(n)/\sqrt{2n}$ approaches **1** just after triangular
numbers and **3** at triangular numbers. There is no single limiting
coefficient. This leaves open the weaker two-sided order bound and
termination for arbitrary starts.

## Which step counts?

At $x$ on step $k$, try $x-k$ if positive and unvisited. Otherwise try
$x+k$ if unvisited. If neither works, stop at step $k$. The initial value
counts as a term, so this first failed step equals the number of terms
already seen. For instance $8,7,5,2,6,1$ gives $a(8)=6$, as in the
[original example](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A308/A308419.seq).

## Proof

From $T_m+r$, for $1\le r\le m+1$, the first $m$ steps all subtract.
The walk decreases strictly to $r$. In reverse order the values just
visited are

$$r,\quad r+m,\quad r+2m-1,\quad r+3m-3,\quad r+4m-6,\ \ldots$$

All earlier values are larger. This list controls every possible collision
with the initial descent.

**Long starts.** For $r\in\{m-1,m,m+1\}$, after $i$ pairs of extra steps
the current value is $r-i$, for $0\le i\le m-2$. Indeed the next step
$m+2i+1$ is too large to subtract. If $i<m-2$, adding gives $r+m+1+i$,
strictly between the second and third displayed values. It is larger
than any earlier high value of the extra pairs. Subtracting $m+2i+2$
then gives the new positive low $r-i-1$. At $i=m-2$, however, addition
would give the visited value $r+2m-1$. The failed step is $3m-3$.

**Short starts.** For $r=1$ and $m\ge13$, the part after reaching 1 is

$$m+2,\quad 2m+4,\quad 3m+7,\quad 2m+3,\quad m-2.$$

The first two subtractions are unavailable. At the third move subtracting
would give the old value $m+1$, forcing another addition. The next two
subtractions are legal. The five displayed values are distinct and fresh
by comparison with $1,m+1,2m,3m-2,4m-5$ and the larger old values.
On step $m+6$ subtraction fails and addition gives $2m+4$ again.

Throughout the block, $m\le\sqrt{2n}\le m+2$. Dividing the exact step
counts by this scale gives the two limits. The argument uses only walks
proved to stop. Lean's `Reports` allows any assignment at other inputs,
and `reports_time` provides a concrete instance with a zero fallback.

## Comparison and verification

Markel Zubia’s 2025 lower bound in A308419 is consistent with both families.
[Shannon’s A334219](https://oeis.org/A334219) tabulates a related first
repeat. Its [table](https://oeis.org/A334219/b334219.txt) matches the
simulation at **index plus one** for all 10,001 rows, so we compare values
with that shift explicitly. The [ordinary Recamán sequence](https://oeis.org/A005132)
has a fixed start and allows repeats.

On December 28, 2026, searches for A308419, A334219, A334148, Recamán
stopping times, first repeats and triangular starts across OEIS, GitHub,
the web, Crossref and DataCite located no earlier proof of these families.
Historical priority and independent review remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof, Lean formalization,
simulation and exposition.

From this directory with elan and Python 3, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_walk.py
```

Lean 4.33.1 checks `FirstCollision.short`, `long`, `limit_one`, `limit_three`,
`no_limit`, `reports_time` and `refutation`. Only `propext`, `Classical.choice`
and `Quot.sound` appear in the audit. The script runs `leanchecker`.
The independent simulation checks the prefix and 3,979 instances through
$m=1000$. To reproduce the shifted comparison, download the table above
and run `python3 check_walk.py b334219.txt`. Both checks passed.

The original [pull request #194](https://github.com/sarveshkapre/discoveries/pull/194) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
