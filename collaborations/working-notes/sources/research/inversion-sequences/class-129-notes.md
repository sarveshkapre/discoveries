# Class 129 research notes

[Conjecture 2(2) of Callan, Jelínek, and Mansour](https://doi.org/10.37236/11603)
compares avoidance of 100, 110, 201 with avoidance of 100, 120, 210. The
same paper shows that the two sides can be replaced by 101, 110, 201 and
110, 120, 210, respectively. The record for the latter class is
[OEIS A279569](https://oeis.org/A279569).

The right-hand generating function and asymptotic analysis are also in a
[paper draft](class-1953a.pdf) with [LaTeX source](class-1953a.tex).

```sh
lake build Class129Patterns Class129Recurrence Class129Kernel
lake env leanchecker Class129Patterns Class129Recurrence Class129Kernel
python3 check_class129.py 300
```

## Two continuation recurrences

For 101, 110, 201, an equal pair at value \(a\) requires all future
values to be at least \(a\). A descending pair \(a>b\) removes the
interval \((b,a]\) from future choices. Therefore, if \(M\) is the
largest value seen so far and \(x\le M\) is appended, all future
choices in \((x,M]\) are removed. Values above \(M\) are fresh.

Compress the legal choices that are at most \(M\) to a list in
increasing order. Its first and last values are seen. Record the
numbers of unused values between its consecutive seen values in
a list \(\alpha=(g_1,\ldots,g_r)\), and record the number \(h\) of
fresh choices above \(M\). After the compulsory zero, the state is
\((\varnothing,1)\).

- Choosing any of the \(r+1\) seen values retains that value alone
  in the old part and gives \(h+1\) fresh choices.
- Choosing an unused value in gap \(g_i\) leaves the preceding
  gaps and truncates the chosen gap to \(d\), where \(0\le d<g_i\).
  The chosen value is now the last seen value. The fresh count is \(h+1\).
- Choosing the fresh value with \(d\) smaller fresh values appends
  a gap \(d\) and leaves \(h-d\) fresh choices, with \(0\le d<h\).

For continuation series \(F_\alpha(h)\) marked by \(z\), the resulting
equation is

$$
F_\alpha(h)=1+z\left[(r+1)F_\varnothing(h+1)
+\sum_{i=1}^r\sum_{d=0}^{g_i-1}F_{\alpha_{<i},d}(h+1)
+\sum_{d=0}^{h-1}F_{\alpha,d}(h-d)\right].
$$

For 110, 120, 210, any two earlier entries strictly above the next
value create exactly one of the three forbidden patterns. Thus the
next value is at least the second-largest previous entry, counting
multiplicity. Let \(g\) be the largest minus the second largest and
\(h\) count the choices at least as large as the maximum. Treat the
second largest as zero at the initial word \(0\), so the initial state
is \((0,2)\). Choosing a value below the maximum changes \(g\) to
some \(a\in[1,g]\) and \(h\) to \(h+1\). Choosing a value at or above
the maximum changes the state to \((d,h-d+1)\), where \(0\le d<h\).
Hence

$$
R(g,h)=1+z\left[\sum_{a=1}^{g}R(a,h+1)+
\sum_{d=0}^{h-1} R(d,h-d+1)\right].
$$

## Reducing the left recurrence to two integer parameters

Call each seen legal value a marker. Write \(p\) for the number of old
unused legal values and \(h\) for the number of fresh ones. Until a marker
is chosen, only these counts affect the moves. A choice of the old unused
value with \(a\) old unused values below it gives \((a,h+1)\), for
\(0\le a<p\). A choice of the fresh value with \(d\) fresh values below it
gives \((p+d,h-d)\), for \(0\le d<h\). Each move creates a marker at the
new end of the old part. Let \(U\) sum a function over these moves.

Let \(Y_m(p,h)\) count \(m\)-step continuations where the first repeat, if
one occurs, chooses the starting top marker or a marker created during
the continuation. Let \(Z_m(p,h)\) count \(m\)-step continuations where a
specified existing marker, with \(p\) unused old values above it, is the
first repeated value. Before repeating that marker, every choice must
be unused and above it. On repeating it, the old part becomes a single
marker and the fresh count increases by one. Thus

$$
Z_{m+1}(p,h)=Y_m(0,h+1)+(UZ_m)(p,h),\qquad Z_0=0.
$$

In a continuation counted by \(Y\), if the starting top marker is
repeated first, the contribution is \(Z_{m+1}(0,h)\). Every other
continuation takes an unused move first. The marker created by that
move becomes the top marker, and any older marker is ineligible as a
first repeat for this part of the count. Therefore

$$
Y_{m+1}(p,h)=Z_{m+1}(0,h)+(UY_m)(p,h),\qquad Y_0=1.
$$

For an arbitrary old part, the remaining possibilities for the first
repeat are exactly the older markers. If their unused-above counts are
\(p_1,\ldots,p_r\), the full continuation count is
\(Y_m(p,h)+\sum_i Z_m(p_i,h)\). At the root the count for inversion
sequences of length \(m+1\) is \(Y_m(0,1)\).

[Lean](Class129Recurrence.lean) verifies the full gap-count reduction and
the additional identity
\(Y_m(p+1,h)-Y_m(p,h)=Z_m(p,h)\) for every \(m,p,h\). Increasing \(p\) by
one adds the old-unused move to \((p,h+1)\). The remaining change is
the sum of the first differences of \(Y_{m-1}\) over unused moves.
Telescoping gives precisely the recurrence for \(Z_m\).
[The pattern lemmas](Class129Patterns.lean) verify the forbidden-interval
update for the left patterns and the second-largest rule for the right
patterns.

## Exact checks

In coordinates \((t,h)=(p+h,h)\), unused moves stay at the same total
and decrease \(h\), or decrease the total and increase \(h\) by one.
This makes the recurrence computable through length \(N\) with
\(O(N^3)\) integer additions and \(O(N^2)\) stored integers. The
[replay script](check_class129.py) compares the compact left and right
recurrences through length 300 when invoked with `300`, and validates
both compact recurrences against the original recurrences through length
17. At length 17 the common count is 53,739,936,609. The proof below
identifies the generating functions at every coefficient.

The simple extension \(F_\varnothing(h)=R(0,h+1)\) already fails
at \(h=2\) and three continuation moves, where the left count exceeds
the right count by one.

## A second left recurrence by prepending a zero

There is also a positive two-parameter succession rule for the left
pattern set. Delete the leading zero and decrease each positive entry
by one. This preserves avoidance of `101`, `110`, and `201`. A strict
ordering among three values cannot be created by the collapse. Any new
equality from the collapse would be at zero, which cannot be the larger
repeated value in `101` or `110`.

In the inverse operation, prepend zero, increase all entries that were
positive, and choose which existing zeros to increase to one. Among the
existing zeros, the ones must be a single one or a final run. Indeed, a
zero between two ones creates `101`, and a zero after two ones creates
`110`. An unchanged zero after a positive entry cannot precede a raised
zero, since that would create `201`. These tests suffice. An occurrence
using a former positive value is otherwise unchanged after collapsing,
and the prepended zero cannot start any forbidden pattern.

Let \(p\) be the number of initial zeros and \(s\) the number of later
zeros. The empty word has label \((0,0)\). The allowable child labels
are as follows, with one child per choice in each row.

| Choice | Child labels |
| --- | --- |
| Raise no zeros | \((p+1,s)\) |
| Raise the first noninitial zero if \(s>0\) | \((p+1,s-1)\) |
| Raise one initial zero | \((j,p+s-j)\) for \(1\le j\le p\) |
| Raise a final run of at least two zeros in the zero subsequence | \((j,0)\) for \(1\le j\le\min(p+1,p+s-1)\) |

The recurrence agrees with the right-growing count through length 40.
This gives a second route to comparing the original classes, using only
positive transition weights on both sides.

Let \(A(x,y)\) mark \(p,s\), with \(z\) marking length, and let \(S(x)\)
sum the contributions from the final row of the table before multiplying
by \(z\). The other three rows give

$$
A(x,y)=1+zS(x)+zxA(x,y)+\frac{zx}{y}(A(x,y)-A(x,0))
  +\frac{zx}{y-x}(A(y,y)-A(x,y)).
$$

The kernel after multiplication by \(y(y-x)\) is
\((1-zx)y(y-x)+zx^2\). Its two roots \(u,v\) in \(y\) have
\(u+v=x\) and \(uv=zx^2/(1-zx)\). Writing \(D(x)=A(x,x)\),
the evaluations at both roots eliminate \(S\) and give

$$
A(x,0)=\frac{uD(u)-vD(v)}{u-v}.
$$

There is also an identity from eliminating the coefficient of \(y\)
between the expression for \(S(x)\) and the constant coefficient in
the same functional equation:

$$
zx^2 A(x,1)=(1-x)(1-A(x,0))+zxD(1).
$$

These identities reduce the left series to its diagonal. The final
section identifies \(D(1)\) with the right series by a basic
hypergeometric transformation.

## Generating function for the right-hand class

The class avoiding `110`, `120`, `210` is Class 1953A of Britt and Beaton.
Their [Section 3.7](https://arxiv.org/html/2512.21943v4#S3.SS7) gives a
functional equation based on growing on the left. The right-growing
rule above leads to a different kernel equation, which can be iterated.
Write \(a_n\) for the counts, including \(a_0=1\).

Let \(G(x,y)\) be the ordinary generating series of the tree rooted at
the state \((g,h)=(0,2)\), with weights \(z^m x^g y^{h-2}\) for each path
of length \(m\) from the root. Put \(Q(y)=G(1,y)\), so
\(\sum a_nz^n=1+zQ(1)\). The two parts of the right move rule give

$$
G(x,y)=1+\frac{zxy}{1-x}\bigl(Q(y)-G(x,y)\bigr)
   +z\frac{y^2Q(y)-x^2Q(x)}{y-x}.
$$

The divided differences are interpreted coefficientwise as polynomials.
Put \(\phi(y)=1/(1-zy)\) and \(T(y)=y^2Q(y)\). Multiplying by
\(1-x\) and then setting \(x=\phi(y)\) eliminates \(G\). After clearing
the remaining divided difference and cancelling nonzero formal series,

$$
T(\phi(y))=(1+d(y))T(y)-d(y)y^2,
\qquad d(y)=\frac{\phi(y)-y}{zy^2}.
$$

Let \(t=1+zt^3\) be the ternary-tree series. At \(y=t^2\) we have
\(\phi(y)=t\), \(d(y)=-1\), and consequently \(T(t)=t^4\). The iterates
of \(\phi\) from \(1\) and from \(t\) both converge coefficientwise to
the same series \(c=1+zc^2\), because
\(\phi(u)-\phi(v)=z\phi(u)\phi(v)(u-v)\).

For the orbit \(u_0=1\), \(u_{j+1}=\phi(u_j)\), define

$$
d_j=z^j u_{j+1}\prod_{i=1}^{j-1}u_i^2,
\quad P_j=\prod_{i=0}^{j-1}(1+d_i),
\quad B_0=0,\quad B_{j+1}=(1+d_j)B_j-d_j u_j^2.
$$

Empty products are one. The formula for \(d_j\) follows by applying the
difference identity to consecutive orbit elements, starting from
\(u_1-u_0=z u_1\). Thus \(T(c)=P_\infty T(1)+B_\infty\).

For a second orbit \(v_0=s\), \(v_{j+1}=\phi(v_j)\), define

$$
e_j=-(s-1)z^j v_{j+1}\prod_{i=0}^{j-1}v_i^2,
\quad W_0(z,s)=s^4,\quad W_{j+1}=(1+e_j)W_j-e_jv_j^2.
$$

At \(s=t\) the difference identity and \(v_1-t=-zt^2(t-1)v_1\) give
\(e_j=d(v_j)\). It follows that \(W_\infty(z,t)=T(c)\), giving an
explicit expression in terms of convergent products and affine iterates:

$$
\boxed{\displaystyle\sum_{n\ge0}a_nz^n
=1+z\frac{W_\infty(z,t)-B_\infty(z)}{P_\infty(z)}.}
$$

## Asymptotics of Class 1953A

Put \(\rho=4/27\). For \(|z|\le3/20\) and \(|s|\le8/5\), both orbits
remain bounded by \(8/5\), since \(1/(1-(3/20)(8/5))=25/19<8/5\).
The quantities \(d_j\) and \(e_j\) are uniformly
\(O((48/125)^j)\), so the products and affine recurrences converge
uniformly on these domains. For \(j\ge1\), \(|d_j|<1\), and
\(1+d_0=(2-z)/(1-z)\) is nonzero. Hence \(P_\infty\) has no zeros
there. The right-hand side of the boxed formula is analytic wherever
the ternary-tree branch \(t(z)\) is analytic and \(|t(z)|<8/5\).

The defining polynomial for \(t\) has no multiple finite root on
\(|z|=\rho\) except at \(z=\rho\), where \(t=3/2\). The nonnegative
ternary-tree coefficients \(\binom{3n}{n}/(2n+1)\), given by Lagrange
inversion, have radius \(\rho\) and sum to \(3/2\) at \(\rho\).
Consequently \(|t(z)|\le3/2\) on the closed circle, and the boxed
expression is analytic in a dented disk at \(\rho\).
Inverting \(z=(t-1)/t^3\) at \(t=3/2\) gives

$$
t(z)=\frac32-\frac{\sqrt{3}}2\sqrt{1-z/\rho}+O(1-z/\rho).
$$

The coefficient of \(-\sqrt{1-z/\rho}\) in \(\sum a_nz^n\) is
\(\rho\sqrt{3}\,\partial_s W_\infty(\rho,3/2)/(2P_\infty(\rho))\).
It is strictly positive. To certify the derivative sign, work on
\(|s-3/2|\le1/10\) at \(z=\rho\). Here \(|e_j|\le(2/5)^j\), and
with \(M=8/5\) the recurrence gives

$$
|W_j|+M^2\le (M^4+M^2)\prod_{i\ge0}(1+(2/5)^i)<55.
$$

For the last inequality, the factor at \(i=0\) is two and the
remaining product is at most \(1/(1-\sum_{i\ge1}(2/5)^i)=3\).
The tail after step \(J\) is bounded by \(92(2/5)^J\) in that disk, so
Cauchy's estimate bounds the error in the derivative at its center
by \(920(2/5)^J\). At \(J=10\), this is less than \(1/10\), while
the finite rational recurrence gives \(\partial_s W_{10}(\rho,3/2)>4/5\).
Both rational inequalities are checked by `critical_derivative_margin`
in [Lean](Class129Recurrence.lean). The right-growing functional
equation is checked by `rightSeries_kernel` in [Lean](Class129Kernel.lean).
The analytic estimates and coefficient transfer are currently written
proofs.

Square-root transfer therefore proves

$$
a_n\sim
\frac{\rho\sqrt 3\,\partial_s W_\infty(\rho,3/2)}
     {4\sqrt\pi\,P_\infty(\rho)}\,
\left(\frac{27}{4}\right)^n n^{-3/2}.
$$

The expression for the constant evaluates numerically to approximately
\(0.01116841071267034\), agreeing with the estimate recorded in
[OEIS A279569](https://oeis.org/A279569). The proof uses the standard
[singularity-analysis transfer theorem](https://algo.inria.fr/flajolet/Publications/book.pdf).

## All-length equality by Bailey's transformation

The argument below proves the equality of the two reduced pattern
classes. Callan, Jelínek, and Mansour give the equivalences
\(\{100,110,201\}\sim\{101,110,201\}\) and
\(\{100,120,210\}\sim\{110,120,210\}\) in their discussion of
[Class 129](https://doi.org/10.37236/11603). Consequently the equality
of the reduced classes settles their Conjecture 2(2). This is a
written proof. The full chain of deductions through Bailey's
transformation has yet to be formalized in Lean.

### The left kernel on a Möbius orbit

Use the left prepending series \(A(x,y)\) above, with \(D(w)=A(w,w)\),
\(L=D(1)\), and \(B=L-1\). Write \(A_0=A(x,0)\). If \(u+v=x\) and
\(uv(1-zx)=zx^2\), the kernel evaluations give

$$
A_0=\frac{uD(u)-vD(v)}{u-v},
\qquad \frac{x(1+zS)}{1-zx}=\frac{u^2D(u)-v^2D(v)}{u-v}.
$$

The specialization at \(y=1\), using
\(zx^2A(x,1)=(1-x)(1-A_0)+zxL\), gives

$$
\frac{x(1+zS)}{1-zx}=L+M+uv-M A_0,
\qquad M=x+\frac{1-x}{zx}=1+\frac{x(1-x)}{uv}.
$$

For \(J(w)=w(D(w)-L)/(1-w)\), each coefficient of \(J\) in \(z\) is
a polynomial in \(w\) and \(J(0)=0\). The preceding equations imply

$$
(x-u^2)J(u)-(x-v^2)J(v)=(u-v)(uv-Bx).
\tag{L1}
$$

To see the cancellation, substitute \(wD(w)=Lw+(1-w)J(w)\) and use
\(uv(u+M)=(1-v)(x-u^2)\), its symmetric version, and
\(1-x+uv=(1-u)(1-v)\).

Let \(\tau=1+z\tau^3\) be the ternary-tree series, and take an orbit
\(\xi_0=\tau^2,\ \xi_{j+1}=\phi(\xi_j)\) with
\(\phi(\xi)=1/(1-z\xi)\). For one step \(\xi\mapsto\eta\), set
\(u=(\xi-\eta)/(\eta-1)\), \(v=\xi-\eta\), and \(x=u+v=\eta u\).
Then \(uv(1-zx)=zx^2\). The \(u\) of the next step is the current \(v\),
and on the first step \(u=\eta=\tau\). The successive \(u,v\) tend to
zero coefficientwise. In these variables (L1) becomes

$$
J(v)=\lambda J(u)+(1-\lambda)(B-m),
\qquad
\lambda=\frac{\eta-u}{\eta-(\eta-1)v},
\qquad m=\frac v\eta.
\tag{L2}
$$

Here \(\eta-(\eta-1)v-(\eta-u)=\eta(2-\eta)u\).
Since \(\lambda_0=0\) and \(J(v_j)\to0\), the all-length left count
is given by

$$
B=\sum_{j\ge0}(1-\lambda_j)m_j\prod_{i>j}\lambda_i
 =\sum_{j\ge0}(m_j-m_{j+1})\prod_{i>j}\lambda_i.
\tag{L3}
$$

The second expression is summation by parts. The differences
\(\xi_j-\xi_{j+1}\) gain one power of \(z\) per step, so the sums and
products converge coefficientwise.

### Products on the common orbit

Introduce \(q\) by \(z=q/(1+q)^2\), and use the parameter \(r\) given by

$$
\xi(r)=\frac{(1+q)(1-r/q)}{1-r},\qquad
\phi(\xi(r))=\xi(qr),\qquad k=z\xi(r)=\frac{q-r}{(1+q)(1-r)}.
$$

The reflection \(k\mapsto1-k\) sends \(r\) to \(1/r\). Let \(a,b,c\)
be the roots of the cubic numerator of \(z-k(1-k)^2\) in \(r\),
where \(\xi(a)=\tau^2\). This numerator is

$$
q(1+q)(1-r)^3-(q-r)(1-qr)^2 .
$$

Its leading coefficient is \(-q\) and its constant coefficient is
\(q^2\), so \(abc=q\). In the right orbit recurrence write
\(T(\phi(\xi))=\alpha(r)T(\xi)+\beta(r)\), where
\(T(\xi)=\xi^2G(1,\xi)\). The right recurrence and (L2) give

$$
\begin{aligned}
\alpha(r)
 &=\frac{(1-r/a)(1-r/b)(1-r/c)}
 {(1-r/q)^2(1-qr)},\\
z\beta(r)
 &=-\frac{(1+q)(1-q)^2}{q}\frac{r}{(1-r)(1-qr)},\\
\lambda(r)
 &=\frac{\alpha(r)}{\alpha(1/r)}
 =\frac{1-qr}{1-r/q}
   \frac{(1-r/a)(1-r/b)(1-r/c)}{(1-ar)(1-br)(1-cr)},\\
m(r)&=-\frac{(1-q)^2r}{q(1-r)^2}.
\end{aligned}
\tag{P}
$$

For instance, the two right coefficients at \(k\) and its reflection
are \(\alpha(r)=[z-k(1-k)^2]/[k^2(1-k)]\) and
\(\alpha(1/r)=[z-k^2(1-k)]/[k(1-k)^2]\). The quotient is the coefficient
in (L2). Also \(m=\xi/\eta-1=k(1-k)/z-1\).

Use \((x_1,\ldots,x_s)_j=\prod_{h=1}^s(x_h;q)_j\) for the
\(q\)-Pochhammer products, including \(j=\infty\). On the orbit
\(r=a q^j\), the first factor of \(\lambda\) in (P) telescopes to
\(1/[(1-aq^j)(1-aq^{j+1})]\) in \(\prod_{i>j}\lambda_i\).
Moreover,

$$
m(r)-m(qr)
=-\frac{(1-q)^3}{q}\frac{r(1-qr^2)}{(1-r)^2(1-qr)^2}.
$$

Substituting in (L3) gives \(B=K\,{}_8W_7\), with

$$
\begin{aligned}
{}_{8}W_7
 &= {}_{8}W_7(a^2q;\,abq,acq,a,a,a;\,q,q),\\
K&=-\frac{(1-q)^3a}{q}
 \frac{(q,aq/b,aq/c,aq^2,aq^2,aq^2)_\infty}
      {(a^2q^2,abq,acq,a,a,a)_\infty}.
\end{aligned}
\tag{L4}
$$

The very-well-poised factor is
\((1-a^2q^{2j+1})/(1-a^2q)\). The argument is \(q\) since
\(abc=q\). The factors \((a)_j/(aq^2)_j\) arise from
\(1/[(1-aq^j)(1-aq^{j+1})]\).

### The transformation

The right orbit \(r=a q^j\) starts at \(\tau^2\) and its first
coefficient \(\alpha(a)\) is zero. The orbit from \(\xi=1\) starts at
\(r=q^2\). Both orbits tend to \(\xi=1+q\). Therefore, writing
\(P_1=\prod_{i\ge0}\alpha(q^{i+2})\), the right ordinary generating
function minus one is

$$
B_R
=\frac{1}{P_1}\sum_{j\ge0}z\beta(aq^j)\prod_{i>j}\alpha(aq^i)
 -\sum_{j\ge0}\frac{z\beta(q^{j+2})}
                       {\prod_{i=0}^j\alpha(q^{i+2})}.
\tag{R1}
$$

Direct substitution of (P) reduces (R1) to \(C_1\Phi_1+C_2\Phi_2\),
where

$$
\begin{aligned}
\Phi_1&={}_3\phi_2(a,a,a;\,aq/b,aq/c;\,q,q),\\
\Phi_2&={}_4\phi_3(q^2,q^2,q^2,q;\,q^3/b,q^3/c,q^3/a;\,q,q),\\
C_1&=-\frac{(1-q)^3a}{q}
 \frac{(q,aq/b,aq/c,q^2,q^2,q^2)_\infty}
      {(a,a,a,q^2/a,q^2/b,q^2/c)_\infty},\\
C_2&=\frac{q(1-q)^3}
 {(1-q^2/a)(1-q^2/b)(1-q^2/c)}.
\end{aligned}
\tag{R2}
$$

In the first sum the two factors in the denominator of \(\beta\)
replace \((aq^2)_j\) by \((a)_j\). Its prefactor includes
\(P_1^{-1}=(q,q,q^3)_\infty/(q^2/a,q^2/b,q^2/c)_\infty\).
In the second sum the three numerator products reduce to
\((q^2)_j^3\), and the explicit upper parameter \(q\) cancels the
conventional \((q)_j\).

Apply [Bailey's nonterminating transformation, DLMF 17.9.16](https://dlmf.nist.gov/17.9.E16)
with parameters \((A_*,B_*,C_*,D_*,E_*,F_*)=(a^2q,abq,acq,a,a,a)\).
Its first series is \(\Phi_1\) after cancellation of \(a/q\); its
second is \(\Phi_2\). The respective product multipliers are

$$
\frac{(a^2q^2,q^2,q^2,q^2)_\infty}{(aq^2,aq^2,aq^2,q^2/a)_\infty},
\qquad
\frac{(a^2q^2,a/q,a,a,a,q^3/b,q^3/c)_\infty}
     {(aq/b,aq/c,aq^2,aq^2,aq^2,q,a/q^2)_\infty}.
$$

Multiplication by \(K\) gives \(C_1\) and \(C_2\). In the first
simplification \(abq=q^2/c\) and \(acq=q^2/b\); in the second,
\((a/q)_\infty/(a/q^2)_\infty=(1-a/q^2)^{-1}\).
Thus \(B=B_R\). All products and series can be evaluated for
sufficiently small positive \(q\) with nonvanishing denominators.
Indeed the root \(a=-q^2+O(q^3)\) is negative, and the other two roots
have magnitude of order \(q^{-1/2}\); the displayed product parameters
then have modulus below one or are negative real parameters. The
orbit formulas define analytic germs at \(z=0\), since \(\phi\) is
uniformly contractive on the small-\(z\) orbits and the product
coefficients tend geometrically to their limits. Equality on that
real interval implies equality of the coefficients of the two
ordinary generating functions.
