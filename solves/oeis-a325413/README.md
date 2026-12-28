# Which integers occur as maximum omega-sequence sums?

Gus Wiseman asked which nonnegative integers occur in
[OEIS A325413](https://oeis.org/A325413) on April 24, 2019
([source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A325/A325413.seq)).
The missing values are exactly **2, 4, 6, 7 and 11**. In fact the
maximum is **$n+5$ for every $n\ge7$**. Its first seven values, starting
with the empty partition, are $0,1,3,5,8,9,10$.

For a partition $P$, form $D(P)$ by taking one multiplicity for each
distinct part. Keep repeated multiplicities. Let $F(P)$ be the sum of
the lengths of $P,D(P),\ldots$ through the first singleton, including
that singleton, and put $F(\varnothing)=0$. We maximize $F$ on the
partitions of $n$. The question concerns the range of the maxima.
For instance 11 occurs as an individual score for $n=9$ but is never
a maximum.

## The upper bound

Write $M(n)$ for the maximum. Suppose $P$ has length $l\ge2$ and $r$
distinct parts. Its excess $E=n-l$ satisfies $E\ge r(r-1)/2$ because
the distinct parts alone cost at least $1+2+\cdots+r$ and every extra
part costs at least one. For $r=1$ the score is $l+1$. For $r\ge2$,
the mass of $D^2(P)$ is the length of $D(P)$, namely $r<n$. Thus

$$F(P)=l+r+F(D^2(P))\le l+r+M(r).$$

Induct on $n$ with the claimed exact bounds. For $r\ge5$ the excess is
at least $2r$, so the right side is at most $l+2r+5\le n+5$.
The small values of $r$ explain both the exceptions and the constant.

* For $r=2$, $M(2)=3$ and $E\ge1$ give $F(P)\le n+4$.
  At $n=3$ both parts are distinct, so the score is 5.
* For $r=3$, $M(3)=5$ and $E\ge3$ give $F(P)\le n+5$.
  At $n=6$ all three parts must be distinct, giving the chain of
  lengths $3,3,1$.
* For $r=4$, $M(4)=8$ suffices if $E\ge7$. At $E=6$ the distinct
  sizes are $1,2,3,4$ and only ones can repeat. Hence $D(P)$ has
  at most two distinct entries. The partition $D^2(P)$ has length at
  most two, so its score is at most $2+M(2)=5$.

The empty partition and singletons are terminal. This proves all the
upper bounds by strong induction, using each small maximum only for
strictly larger mass.

## Attainment

For $n\ge7$ take one 3, one 2 and $n-5$ ones. The successive lengths
are $n-3,3,2,2,1$. Their sum is $n+5$. For $4\le n\le6$ one 2 and
$n-2$ ones give lengths $n-1,2,2,1$. For $n=0,1,2,3$ take the empty
partition, $(1)$, $(1,1)$ and $(2,1)$ respectively. This proves the
maximum formula, from which the five omissions follow.

## Evidence and attribution

[A325414](https://oeis.org/A325414) tabulates the score distribution and
[A325415](https://oeis.org/A325415) counts distinct scores. Wiseman's
example at $n=9$ gives 14. The comparison found no earlier proof of
the full range or the eventual exact maximum. This search does not
establish historical priority.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex derived the proof,
wrote the Lean formalization, exposition and independent enumeration,
and ran the checks. Independent review is pending.

From this directory run

```sh
lake exe cache get
sh reproduce.sh
python3 check_partitions.py
```

In [A325413.lean](A325413.lean), `MultiplicitySum.maximum` proves the
exact optimum with attainment over multisets of positive integers.
`MultiplicitySum.range_iff` proves both directions of the proposed range.
The recursion terminates by the decrease of mass plus length. Both
theorems replayed with `propext`, `Classical.choice` and `Quot.sound`.
The separate Python enumerator checked all 81,156 partitions for
$0\le n\le35$. It is a check on the interpretation and small cases.

The original [pull request #175](https://github.com/sarveshkapre/discoveries/pull/175) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
