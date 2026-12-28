# A one-variable test for an ordinary family of five coefficients

For each integer $q\ge4$, let $m=9q+4$ and take the five coefficients
$$
 (m-4,\ 4-m,\ -m,\ m+4,\ -3).
$$
Their sum is one and their height is $H=m+4$. Start with the prescribed
four consecutive terms, translated to $0,1,2,3$ along with every mark.

**Theorem.** Set $G_0=9q^2+20q+16$. At stage $i$ let $p_i$ be the least
nonnegative residue of $G_i$ modulo 3.

* If $p_i=2$, stop.
* If $p_i=0$ or 1, set
  $$
    G_{i+1}=\frac{m(G_i-2-p_i)+17+3p_i}{3}.                 \tag{1}
  $$

Every $G_i$ occurs as a gap in the ordinary greedy sequence. If the test
continues, the next gap of this list is more than $m/4$ times as large.
If it stops, the gaps beginning immediately after $G_i$ alternate
$1,2,1,2,\ldots$. The gaps are unbounded if and only if the test runs
forever.

Any prescribed $p_0,\ldots,p_{n-1}$ in $\{0,1\}$ followed by $p_n=2$
occurs in exactly one residue class of $q$ modulo $3^{n+1}$. The density
of parameters $q$ stopping at $n$ is $2^n/3^{n+1}$. At most
$O(N^{\log 2/\log 3})$ parameters $q\le N$ could run forever.

There is also a two-sided count at every sufficiently large height
scale $R$. Among these rules with $R\le H<2R$, the number for which
some gap exceeds
$$
 B(H)=\exp\!\left(\frac{\log(H/18)\log(H/4)}{\log3}\right)
$$
is $\asymp R^{\log2/\log3}$. This estimate still holds if we count
only terminating examples whose preperiod exceeds $B(H)$ as well.
The preperiod is the least number of initial gaps that must be removed
to give a periodic sequence. In particular there is an infinite sequence
of terminating examples for which the last gap $G$ larger than 2 and
the preperiod $P$ satisfy
$$
 \liminf\frac{\log\min(G,P)}{(\log H)^2}\ \ge\ \frac1{\log 3}.
$$
This theorem leaves open whether any fixed $q$ runs forever.

## The alternating pattern and its interruptions

From a chosen term $y$ with last three gaps $g,h,j$ in reverse
chronological order, the trial $y+d$ proposes the mark
$$
 y+mg+(4-m)j-3d.                                           \tag{2}
$$
Accept the first trial which has no earlier mark and whose proposed mark
differs from the trial and every earlier choice. Repeated marks at an unchosen position are allowed.
A pending mark is one
strictly beyond the current term.

At a term $R$ with $g,h,j=2,1,2$, the choices $R+1,R+3$ make marks
$R+5,R-1$ and restore those gaps. Indeed $R-1$ is a hole and
$R+2$ marks itself. Thus the pattern of choices at offsets $0,1$
modulo 3 continues until a pending mark obstructs one of these choices.
The new marks always lie at offsets 2 modulo 3.

Suppose $M$ is such an obstruction well inside this pattern, with phase
$p=0$ or 1 relative to its origin. In the following table the coordinates
are relative to $M$. Assume the preceding pattern covers at least 12
positions, with no other pending marks through $M+5$ except for marks of
the pattern itself. An additional mark at $M-1$ in the phase 0 row is
harmless. In that row assume also that $M+13-2m$ is unchosen, and in
phase 1 that $M+8-m$ is unchosen.

| Phase | Last regular choice | New choices | Marks made | Mark for the next gap $d$ |
|---|---:|---|---|---|
| 0 | $-2$ | $1,3,4,5$ | $-7,m+3,m+4,13-2m$ | $13-m-3d$ |
| 1 | $-1$ | $2,3,4$ | $-2,2m+3,8-m$ | $16-2m-3d$ |

To check the first row, $-1$ marks itself, 0 is marked, and 2 was
marked by the step from $-3$. In the second row, 0 is marked, and 1
was marked by the step from $-4$. There is no regular mark at 4 in
that row because the obstructed step to 0 did not occur. The negative
marks $-7$ and $-2$ are in the respective omitted classes. The rest
follows directly from (2). In either row the last two gaps before the
trial of size $d$ are both 1.

## The return with no pending marks

Suppose a gap $G>2m$ has ended at $X$, the two preceding gaps were 1 and 1,
$X\le5G$, and there are no pending marks. The choices $X+1,X+3,X+4$
make marks
$$
 M=X+m(G-1)+1,\quad X-1,\quad X+2m+(4-m)G.
$$
Indeed $X+2$ marks itself. The second mark lies inside the gap, and
the third is negative. Next $X+6$ marks $X+2$ after $X+5$ marks
itself. The regular pattern of phase origin $X$ now continues.

The phase of $M$ is $p=G\bmod 3$. For $p=2$ the pattern continues
forever. Otherwise both the relevant unchosen mark in the interruption
table and the first mark in the last column are well inside the preceding
regular stretch, since $G>2m\ge80$ and $M-X>70m$. The former lies
in the omitted class.
The latter, and the marks descending from it in steps of 3, have phase
0. The descent runs through $X$ and finds its first hole at $X-3$.
Consequently the next gap $G'$ satisfies
$$
 3G'=M-X+13-m+(3-m)p+3=m(G-2-p)+17+3p .
$$
It exceeds $mG/4$ since $G>2m$. In particular $G'>2m$, so the trial
at this hole passes all the pending marks from the table. The new term
is
$$
 X'=M+5-p+G'=X+4G'+m(1+p)-11-4p.
$$
We have $X'\le5G'$ since $5G+2m<mG/4<G'$. This proves the return
under the stated hypotheses.

## Reaching the return from the prescribed seed

Write $r=(m+23)/3=3q+9$, a multiple of 3. The initial choices after 3
are $6,7,9,10,12$ with marks
$$
 -2,\quad M_1=2m+7,\quad 5,\quad 18-m,\quad 8 .
$$
Here 4, 8 and 11 mark themselves, while 5 would mark 1. The regular
pattern starts at 6. In particular all multiples of 3 through $M_1-3$
are chosen.

**First jump of size $r$.** The obstructing mark $M_1$ has phase 0.
The table applies since $M_1+13-2m=20$ is omitted. The descending
marks start at $M_1+10-m=m+17$, a multiple of 3. They reach 0 before
the first hole at $-3$. This gives the gap $r$ ending at
$$
 X=M_1+5+r=2m+12+r .
$$
Only $3m+10,3m+11$ are still pending. Since $X<10r$, the mark
$X+2m+(4-m)r$ is negative. As in the return, the choices at offsets
$1,3,4,6$ establish the regular pattern from $X$ and add the distant mark
$$
 U=X+m(r-1)+1 .
$$
The first old mark has phase 2, and the second has phase 0.

**Second jump of size $r$.** Put $M_2=3m+11$. Here $M_2-X=m-1-r$
exceeds 12. Use the phase 0 row only through $M_2+4$.
The hypothesis on the mark of $M_2+5$ is unnecessary for these steps. The trial at
$M_2+5$ would mark $M_2+13-2m=m+24$, which is chosen in the initial
regular region, at phase 1. The marks for trials of gap $d$ after
$M_2+4$ are $m+27-3d$. They descend through 7, then reach the hole 4.
Thus the gap is again $r$ and ends at
$$
 Y=M_2+4+r=3m+15+r .
$$
The accepted trials at the first two jumps have no earlier marks.
In both cases the forward marks just made in the table are farther
ahead than the endpoint, since $r+5<m$. At the second jump $U$ is
farther ahead still.

The latest gaps at $Y$ are $r,1,2$ in reverse chronological order.
The same four offsets $1,3,4,6$ work because the second offset choice
uses the gap 1 before $r$, and $Y+2m+(4-m)r<0$ since $Y<11r$.
The first of these choices now makes the distant mark
$$
 V=Y+m(r-2)+5=U+7.
$$
The two nearer marks left by the table are $E=4m+14$ and $E+1$.
We have $E-Y=m-1-r$ and $V-E=27q^2+69q+39$, both multiples of 3.

**Two consecutive obstructions.** After $E-2$ the next choice is
$E+3$. Indeed $E-1$ marks itself, $E,E+1$ are marked, and $E+2$
was marked by the step from $E-3$. Direct substitution gives this
short continuation.

| Choice | Mark |
|---|---|
| $E+3$ | $E-13$ |
| $E+4$ | $E+8+3m$ |
| $E+6$ | $E+2$ |
| $E+7$ | $m+37$ |
| $E+9$ | $E+5$ |

The first mark is an omitted position of the region from $Y$ and
$m+37$ is omitted in the initial regular region. Both $E+5$ and
$E+8$ mark themselves when tried. The regular pattern now runs from
$E+3$, omitting $E+8+3m$ and $U=V-7$ by phase.

**First jump with no remaining marks.** At $V$ use the complete phase
0 row, since $V+13-2m$ lies in the omitted class within this regular
stretch. The choice $V+1$ marks $V-7=U$, which is allowed since $U$
was marked but never chosen. The marks $V+13-m-3d$ descend through $E+3$, then reach
the hole $E$. Hence the gap and its endpoint are
$$
 G_0=(V+13-m-E)/3=9q^2+20q+16,\qquad
 X_0=V+5+G_0=36q^2+125q+90 .
$$
Here $G_0>2m$, so all pending marks have been passed and the trial is
accepted. The two preceding gaps were 1 and 1, and $X_0\le5G_0$.
This establishes all the hypotheses of the return.

## Prescribing the phases

Fix $s\ge0$ and change $q$ to $q+h3^s$, keeping both parameters at
least 4. Then $m$ changes by $h3^{s+2}$ and
$$
 \Delta G_0\equiv 2h3^s\pmod{3^{s+1}} .
$$
Until stage $s$, the residues on the two runs therefore agree whenever
defined. More precisely, if the first $s$ phases are binary, then
$$
 \Delta G_i\equiv2h3^{s-i}\pmod{3^{s-i+1}},\qquad 0\le i\le s.
$$
For $i<s$ the equal phases allow subtraction in (1), and division by
3 removes exactly one power of 3 from the congruence. The multiplier
$m$ is 1 modulo 3 and the change in $m$ contributes a multiple of
$3^{s+1}$ after division. This proves the assertion by induction.
Consequently each allowed prefix of length $s$ has exactly one extension
modulo $3^{s+1}$ for each of the three choices of $p_s$.

This proves the density formula. For any $N\ge4$, take
$s=\lceil\log_3 N\rceil$. Only $2^s$ residue classes modulo $3^s$
survive the first $s$ stages. Each contains at most one integer in
$[4,N]$, proving the bound on possible infinite runs.

## Counting examples with large gaps

If the test stops at $n$, then $G_n$ is both the maximum gap and the
last gap larger than 2. Indeed the only gaps larger than 5 before $G_0$
are the two gaps of size $r$, and the interruption table accounts for
every step between successive $G_i$'s. For $n\ge1$ the regular stretch
preceding $G_n$ has length in coordinates
$m(G_{n-1}-1)+1>3G_n$ up to its obstruction. It contains at least $G_n$
choices before the interruption. A periodic tail must start strictly
after the last gap larger than 2, since all later gaps alternate.
Thus $P\ge G_n$.

For every defined stage,
$$
 (m/3)^{i+2} < G_i < H^{i+2}.
$$
The upper bound follows from $G_0<H^2$ and $G_{i+1}<mG_i$.
For the lower bound, $G_0-4>m^2/9$ and
$G_{i+1}-4>(m/3)(G_i-4)$ by (1).

Take $n=\lfloor\log_3(R/9)\rfloor-1$ for $R$ sufficiently large.
The interval $R\le9q+8<2R$ has length $R/9$ in the parameter $q$,
at least $3^{n+1}$. Each of the $2^n$ classes terminating at $n$ is
therefore represented. For each representative we have
$n+2>\log_3(R/9)>\log_3(H/18)$ and $m/3>H/4$. Thus
$P\ge G_n>B(H)$.

Conversely if a terminating rule has some gap larger than $B(H)$,
then $H^{n+2}>B(H)$, giving $n+2>\log_3 H-\log_3 72$.
So every rule counted, including any infinite run, survives the first
$s=\lfloor\log_3 R\rfloor-6$ stages. The $2^s$ surviving residue
classes modulo $3^s$ have at most $1+R/(9\cdot3^s)$ representatives
each in the interval. This number per class is bounded by an absolute
constant, proving the matching upper bound.

## Two refinements of the count

The index $P_i$ of the endpoint $X_i$, numbering the first term 0,
also has an exact recurrence. When the test stops at $n$, we have
$P=P_n$.
$$
 \begin{aligned}
 P_0&=18q^2+66q+37,\\
 P_{i+1}&=P_i+2G_{i+1}+\frac{2m-20+(2m-8)p_i}{3}.
 \end{aligned}
$$
Indeed, before $X_0$ we count the four initial terms, the four regular
stretches from $6,X,Y,E+3$ to their respective obstructions, and
$4+3+4$ extra terms at $M_1,M_2,V$. The regular stretches have lengths
$18q+9,6q-6,6q-6,27q^2+69q+36$ and two terms per three positions.
From $X_i$ to the next obstruction the length is
$D=3G_{i+1}+(1+p_i)m-16-3p_i$ and the count is
$2(D-p_i)/3+p_i$. Adding the $4-p_i$ interruption terms proves the
recurrence. The last gap larger than 2 must be removed for periodicity,
and all later gaps are already periodic, giving $P=P_n$.

Uniformly over all terminating rules in this family, as $q\to\infty$,
$$
 G_n=(m/3)^{n+2}(1+O(1/m)),\qquad P=2G_n+O(G_n/m).
$$
Indeed $G_0=m^2/9+O(m)$, and (1) gives $G_{i+1}<(m/3)G_i$.
The lower bound above gives the matching estimate. For $n\ge1$ the
last regular stretch starts at $X_{n-1}\le5G_{n-1}<20G_n/m$.
Its length up to the obstruction is
$3G_n+(1+p_{n-1})m-16-3p_{n-1}$. For $n=0$ this stretch starts at
$E+3=O(m)$ and its length is $3G_0+m-16$. In either case there are
two choices per three positions up to bounded endpoint errors, then at
most four choices before the last large gap. The preperiod counts all
terms strictly before its endpoint. Since $m^2<9G_n$, the estimates
give the asserted formula for $P$.

For any fixed $0<\alpha<1/\log3$, the same two-sided count at the
threshold $\exp(\alpha(\log H)^2)$ has order
$$
 R^{1-\alpha\log(3/2)}.
$$
For the upper bound take $s=\lfloor\alpha\log R\rfloor-2$. The bound
$G_n<H^{n+2}$ implies that every rule counted survives these $s$
stages. There are $2^s$ surviving classes, each represented
$O(R/3^s)$ times. For the lower bound let $n=\lceil\alpha\log(2R)\rceil$.
Then $(n+2)\log(H/4)>\alpha(\log H)^2$ for large $R$, since
$\alpha\log4<2$. Every rule terminating at this $n$ qualifies in both
gap size and preperiod. Each of the $2^n$ terminating classes has
$\asymp R/3^{n+1}$ representatives since $3^{n+1}=o(R)$.
This proves the stated order on both sides.

The script [single_five.py](single_five.py) checks these formulas with
the original five-term expression, including every trial in direct
replays, and verifies the digit construction separately.


## Formal verification

[FiveClassification.lean](../../lean/FiveClassification.lean) proves the
return criterion and the exact least preperiod for every stopping rule
in this family. [FiveGrowth.lean](../../lean/FiveGrowth.lean) constructs
eventually periodic examples for which both a gap and the least preperiod
exceed any prescribed power of the coefficient height. The exponent is
fixed before choosing the example. [AuditFive.lean](../../lean/AuditFive.lean)
specializes this to $q=7$. The asymptotic counts on height intervals
above are written arguments. The underlying residue-class counts are
verified in [DigitCount.lean](../../lean/DigitCount.lean).
