# An exact backward search for the smallest maximum Fibonacci seed

Georg Fischer observed on 9 October 2018 that Rémy Sigrist's
[A286326](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A286/A286326.seq) appears to agree with
Clark Kimberling's [A097368](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A097/A097368.seq)
for every $n>1$. We prove this equality with the original offsets.

* Start with any ordered pair $u,v\ge0$ and continue by addition. Minimize
  $\max(u,v)$ among all walks containing $n$, including at either seed.
* For $1\le k<n$, start with $n,k$ and continue by subtracting each new
  term from its predecessor. The last positive value before the first
  nonpositive term is $T(n,k)$ in Kimberling's
  [A097367](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A097/A097367.seq). Minimize over the row.

For example, column 17 of row 27 runs
$27,17,10,7,3,4,-1$. Reading the positive part backward gives
$4,3,7,10,17,27$. Its seed cost is 4, the minimum in this row. The order
matters, since imposing $u<v$ would discard this walk.

## Why the minima agree

Every row entry is a feasible cost. Indeed, if the last two positive
terms in a regression are $x,y$, then $x-y\le0$. The reversed walk starts
at $y,x$, has cost $y$, and reaches the target by addition.

For the other direction, extend the terminal function to all pairs of
nonnegative integers by setting

$$R(x,y)=
\begin{cases}
R(y,x-y)&y<x,\\
y&y\ge x.
\end{cases}$$

The first coordinate decreases at each step. We have $R(x,0)=x$ and
$R(x,y)\le\max(x,y)$, the latter by induction. Now

$$R(a+b,b)=R(b,a).$$

For $a>0$ this is the recursive step. For $a=0$ both sides are $b$.
Consequently a walk hitting $n$ with predecessor $k$ satisfies
$R(n,k)=R(v,u)\le\max(u,v)$.

If $0<k<n$, this supplies the required column. If $k=0$ or $k\ge n$,
then $R(n,k)\ge n$ and column 1 already costs at most $n$.
The same column suffices for a hit at the very first seed. Thus the
row minimum is at most every admissible cost, and is itself attained.

## Reproduction

In this directory with elan and Python 3.9 or newer, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_rows.py
```

[Lean](A286326.lean) defines the signed recurrence independently of
the natural-number algorithm. `Regression.stop_spec` and `Last.unique`
justify the stopping convention. `row_subset` proves attainability and
`dominate` proves the converse bound. `same_minimum` proves existence
of a common least value for every $n>1$.

The Python test enumerates seed pairs by increasing cost and independently
runs all 49,995,000 regression columns through row 10,000. The common
rows 2 through 10,000 match the normalized digests of
[Sigrist's table](https://oeis.org/A286326/b286326.txt) and
[Robert Israel's table](https://oeis.org/A097368/b097368.txt).

## Source comparison

Sigrist's [forward search](https://oeis.org/A286326/a286326_1.txt)
computes the seed objective. The present argument connects it to
Kimberling's backward array. [Chung, Graham and Spiro](https://arxiv.org/abs/1903.08274)
optimize hitting time. The [2017 programming challenge](https://codegolf.stackexchange.com/questions/147836/)
minimizes the mean with ordered, unequal seeds. Our
[earlier submission on A246399](https://github.com/sarveshkapre/discoveries/pull/172)
studies first occurrences for the **sum** of the seeds. We reuse
its [walk definition](https://github.com/sunidhiashtekar/sarveshkapre-discoveries/blob/dcf58172d638aa12404b32994f908d597f48d070/solves/oeis-a246399/A246399.lean).
Neither the first-occurrence formula nor its proof is used here.

Searches for the three identifiers, Fibonacci regression and minimax
seed costs on 28 December 2026 found no earlier proof of Fischer's
equality. Independent review is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the
argument, Lean proof, test and exposition.

The original [pull request #200](https://github.com/sarveshkapre/discoveries/pull/200) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
