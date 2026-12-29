# Five coefficients suffice

Take the four consecutive terms $1,2,3,4$. For every new term try the
least larger integer that keeps the choices disjoint from the values of
the linear expression on all completed windows of length five. For example,
the coefficients

$$
(-134442,134442,134435,-134428,-6)
$$

give the consecutive choices **10,642,732,645 and 12,416,245,408**.
That gap of 1,773,512,763 is the first in a sequence of jumps. The next
is 39,739,100,364,776. The same rule makes arbitrarily large jumps.

## The theorem

For every integer $r\ge 0$, put $m=134442+279936r$ and $q=m/6$. The rule

$$
(-m,m,m-7,14-m,-6)
$$

has coefficient sum one. It runs forever, its gaps are unbounded, and the
proportions of the integers $1,\ldots,x$ that it chooses have precisely
the following subsequential limits as $x\to\infty$.

$$
\left[\frac47,\frac{4q}{6q+1}\right].
$$

The right endpoint for the displayed example is $89628/134443$.
In particular each rule refutes [Thanh, Conjecture 1.20](https://zenodo.org/records/25410610).
The [18-term argument](../../Observations.md) concerns reproducing a
different, specified sequence. The minimum length for *some*
counterexample is now between three and five. At absolute coefficient bound 16 the
[separate finite calculation](../../shorter/height16/README.md) makes six optimal.

See [QuintMain](../../lean/QuintMain.lean) for
`SignedGreedy.Quint.result` and `exact_jumps`,
[QuintDensity](../../lean/QuintDensity.lean) for `density_interval`
and `no_density`, and [QuintAudit](../../lean/QuintAudit.lean)
for the axiom checks. The proof includes the prescribed start.

## How one missing integer forces a jump

Subtract one from each coordinate. Since the coefficients sum to one,
every mark moves by the same amount. The first four choices are now
$0,1,2,3$. Write $y$ for the most recent choice and $g,h,j$ for the last
three gaps, newest first. Trying $y+d$ would make the mark

$$
y+(7-m)g+mj-6d.
$$

Reject a trial if an earlier mark blocks it, or if its proposed mark
equals the trial or a previous choice. Only accepted trials issue marks.
The test against previous choices makes it possible for a single hole
in a long column of choices to determine the next gap.

1. **Pairs.** Suppose the last four choices are $R-5,R-3,R-2,R$.
   Ahead are marks at $R+2,R+5$, a distant mark $M\equiv R+1\pmod3$,
   and possibly other marks below $M$ in the class of $R+2$.
   While $R+3<M$, the next two choices are $R+1$ and $R+3$.
   The first marks $R+8$, the second marks the hole $R-4$.
   The intervening point $R+2$ was blocked. This restores the hypotheses
   with $R$ increased by three.
2. **The interruption.** On reaching $R=M-1$, both $M$ and $M+1$ are
   blocked. Take $M+2$, marking $M-5$. Only $M+4$ remains marked ahead.
   Trial $M+2+d$ would now mark $M+23-2m-6d$.
3. **The hole.** Suppose $H$ is missing and every point from $H+6$
   through the start of the pairs in the class of $H$ modulo six
   was chosen, with $6G=M+23-2m-H$ and $G\ge3$. The pairs also fill
   this class through $M-1$, since $H\equiv M-1\pmod3$.
   Each $1\le d<G$ marks a previous choice. At $d=G$ the mark
   reaches $H$ and the trial clears the only pending obstacle.
   It lands at $X=M+2+G$ with no mark ahead.

The [pair step](../../lean/QuintPair.lean) and
[jump](../../lean/QuintJump.lean) account for every skipped integer.

## Starting and returning

The first finite calculation ends at $A=16m$. It gives the pair state
there with $M=M_0$ and the missing point $H_0$ below. The second begins
at a jump endpoint $X$. The first three new choices $X+1,X+2,X+3$
issue, in order, a negative mark and marks at $X+2m+2$ and $X+D$, where
$D=mG+3-m$. The first mark is negative since $X\le 8G$. Thus the second
calculation uses the seed $0,1,2,3$ relative to $X$ and a genuine
obstruction at $2m+2$. The distant mark at $D$ lies beyond this calculation.

| Quantity | Initial run | Restart, relative to $X$ |
|---|---:|---:|
| End of finite part | $16m$ | $6m+2$ |
| Choices, counting the seed | $1235346+2572296r$ | $500417+1041984r$ |
| Last hole in the required class | $1387203+2888316r$ | $291290+606528r$ |
| Distant interruption | $10642732642+44317483560r+46135692288r^2$ | $mG+3-m$ |

One past collision needs special care. At the first restart, one
relative mark reaches back beyond the gap. Its value is

$$
E=-3010649401-12541319424r-13060694016r^2.
$$

All other negative marks from the restart table lie strictly inside
the previous gap. At the first restart $A<X_0+E<M_0$ and
$X_0+E\equiv A+2\pmod3$, so the pairs skipped this point.
Subsequent gaps exceed $-E$. See [the initial
step](../../lean/QuintStart.lean) and [the return](../../lean/QuintRestart.lean).

## Exact positions and limiting densities

Set $G_0=(M_0+23-2m-H_0)/6$, $X_0=M_0+2+G_0$.
Let $C$ be the number of choices through $X$ and let primes denote the
next jump. Initially $C_0=7094956394+29544575352r+30757128192r^2$.
The hole calculation and the two choices per three sites give

$$
\begin{aligned}
G'&=qG-(115765+241056r),\\
X'&=X+7G'+560153+1166400r,\\
C'&=C+4G'+336082+699840r.
\end{aligned}
$$

Indeed $6G'=D+23-2m-H$ using the restart hole. Count the restart
table without its initial $X$, then the pairs up to $X+D-1$,
then the two choices $X+D+2$ and $X'$. The [parameter bounds](../../lean/QuintParameters.lean)
give $G'\ge8G+560153+1166400r$, so $X'\le8G'$ and the argument repeats.
In the original coordinates, choices numbered $C-1,C$ are $X-G+1,X+1$.

For each fixed $r$, $X/G\to7q/(q-1)$ and $C/G\to4q/(q-1)$.
Thus $C/(X+1)\to4/7$ just after each jump, whereas
$(C-1)/(X-G+1)\to4q/(6q+1)$ just before it. Between jumps the count
increases by two per three integers up to a bounded error depending
only on $r$. Across each gap the count stays constant until the landing.
These bounds exclude other limits. The change in proportion at one
integer tends to zero, so every intermediate value occurs as a limit.
See [the uniform bounds](../../lean/QuintBand.lean) and
[the crossing argument](../../lean/QuintDensity.lean).

## Checking the finite parts without trusting a simulation

A row $(l,u,g,h,j,d)$ prescribes a transition at each centre
$y=l,l+12,\ldots,u$. Its last three gaps are $g,h,j$ and its next
choice is $y+d$. In [affine.json](affine.json) each field is a pair
of consecutive integers giving the constant and the slope in $r$.
The 230 initial rows and 81 restart rows suffice for all $r$.
For instance the initial row with centres $23,35,\ldots,134471+279936r$
has gaps $1,3,1$ and next step three. At 23 the trials 24, 25 and 26
would mark 24, 18 and 12. The first marks itself and 18 is already
chosen. The trial 26 succeeds because 12 is missing and 26 is unmarked.

* Every centre is the end of the seed or has a matching earlier
  predecessor. The endpoints are disjoint and every prescribed mark
  misses the choices. The check includes the previous gap and the
  exceptional point above.
* Every skipped trial has a reason. In particular, to use a mark
  $s+V-6d'$ to block $y+x$, the step at $s$ must have landed
  by $y$. Substituting $s+V-6d'=y+x$ gives the test $V\ge7d'+x$.
  For long gaps the first trial is checked separately. The two
  parities of the remaining trials give progressions of step twelve.
* Strong induction on the centre identifies these rows with the
  actual choices. Counting the endpoints and checking the final
  holes and outstanding marks yields the table above.

[QuintRun](../../lean/QuintRun.lean) uses kernel reduction on the
two symbolic tables. [QuintSound](../../lean/QuintSound.lean) passes
from polynomial inequalities to all parameters.
[QuintRealize](../../lean/QuintRealize.lean) connects the tables to
the chronological greedy rule. The formal proof takes the literal
[Lean data](../../lean/QuintData.lean) as input.

Run these optional checks from this directory, using Python 3.9 or
newer and a C++17 compiler.

```sh
python3 -IB reconstruct.py > rebuilt.json
cmp rebuilt.json affine.json
python3 -IB generate.py > rebuilt.lean
cmp rebuilt.lean ../../lean/QuintData.lean
python3 -IB uniform.py
python3 -IB corruptions.py
c++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=undefined chronological.cpp -o chronological
./chronological > observed.txt
cmp observed.txt chronological.txt
```

[Reconstruction](reconstruct.py) uses two sample parameters to recover
the affine rows. [The polynomial checks](uniform.py) verify the resulting
identities and bounds for every parameter. [Eight negative controls](corruptions.py)
test changes including one invisible at $r=0$.
[The direct C++ check](chronological.cpp) works in the original coordinates
at $r=0$ and consults the history at the first restart. These programs
supply reproducibility checks. The Lean proof runs without them.
