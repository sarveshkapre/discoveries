# A missing prime in the proposed row LCM of A290318

[Wolfdieter Lang, A290318](https://oeis.org/A290318) (6 August 2017,
definition corrected by Eric M. Schmidt on 16 December 2017,
[pinned entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A290/A290318.seq)) asks whether the least common
multiple of the coefficient denominators in row $n$ is [A002790](https://oeis.org/A002790).
Write $D_n$ for that LCM and $C_n$ for the proposed value.

**For every prime $p\ge5$ there is a row $p\le n<p^2-1$ with
$p\mid D_n$ and $p\nmid C_n$.** In fact $C_n\mid D_n$ always, so the
quotient is unbounded. The first few pairs $(p,n)$ from our construction
are $(5,22),(7,26),(11,92),(13,74)$.

A smaller counterexample can already be read off from older data.
The constant coefficient has denominator [A006233](https://oeis.org/A006233),
which at 15 is 48, whereas $C_{15}=16$. The full row LCM there is 48.
The contribution here is a general separation for arbitrary primes and
a proof from the polynomial definitions.

## Which polynomials?

Let $F_{u,n}(t)=\prod_{j=0}^{n-1}(t+uj)$ and define

$$
P_n(x)=\int_0^1 F_{-1,n}(x+t)\,dt,\qquad
I_u(n)=\int_0^1 F_{u,n}(t)\,dt.
$$

Indeed, integrating $(1+z)^{x+t}$ gives
$z(1+z)^x/\log(1+z)$, the exponential generating function in
[A290317](https://oeis.org/A290317). Thus the denominators in A290318
are those of the coefficients of $P_n(x)$ in the ordinary power basis.
In Lean `row n j` is the coefficient obtained by expanding each
$(x+t)^i$ with the binomial theorem and integrating term by term.

Now $P_n(0)=I_{-1}(n)$, while the substitution $t\mapsto1-t$ gives
$P_n(-1)=(-1)^n I_1(n)$. Both endpoint denominators divide $D_n$,
and the second equals $C_n$ by the integral defining A002790.

## A family of witnesses

Take the least nonnegative residue $a$ solving $3a\equiv2\pmod p$
and set $b=p+1-a$, $n=ap+b$. Here $3\le a<p$, $2\le b\le p-2$
and $n+1<p^2$. The key is that only three terms can survive integration
after reduction modulo $p$.

If $F_{u,n}(t)=\sum c_i t^i$, then $pI_u(n)$ has denominator prime to
$p$. Its reduction is

$$
pI_u(n)\equiv\sum_{1\le j\le(n+1)/p} c_{jp-1}/j\pmod p.
$$

Indeed, every $i+1$ contains at most one factor of $p$. The displayed
residue is nonzero precisely when the reduced denominator of $I_u(n)$
contains $p$.

For $u=\pm1$ each complete group of $p$ factors runs through all residues.
Over $\mathbb F_p$ we get

$$
F_{u,n}(t)=(t^p-t)^a F_{u,b}(t).
$$

Let $f_i=[t^i]F_{u,b}(t)$. Taking $r$ copies of $t^p$ in the first
factor gives exponent $pr+a-r+i$. It contributes when $a-r+i+1=p$,
the only possible multiple since this expression lies between 1 and
$p+2$. Thus $i=b-2+r$ and $r=0,1,2$. Consequently

$$
(-1)^a pI_u(n)\equiv f_{b-2}-\frac a2 f_{b-1}+\frac{\binom a2}{3}\pmod p.
$$

The top coefficients are $f_b=1$, $2f_{b-1}=u b(b-1)$ and
$24f_{b-2}=u^2(3b-1)b(b-1)(b-2)$, by multiplication by the next
linear factor. Multiplying the last congruence by 24 gives

$$
H_u=u^2(3b-1)b(b-1)(b-2)-6aub(b-1)+4a(a-1).
$$

Substituting $b\equiv1-a$ yields

$$
H_1=a(a-1)^2(3a-2)=0,\qquad H_{-1}-H_1=12a^2(a-1)\ne0
\quad\text{in }\mathbb F_p.
$$

Hence $p$ is absent from $C_n$ but present even in the constant
coefficient denominator. This proves the claim. In particular the
integer $D_n/C_n$ is at least $p$ in these rows.

## When does the prime occur anywhere in a row?

There is also a two-digit test. For any prime $p$ with $n+1<p^2$,
write $n=ap+b$ with $0\le a,b<p$. Then

$$
p\mid D_n\quad\Longleftrightarrow\quad a+b\ge p-1.
$$

To see this, write $F_{-1,n}(t)=\sum c_i t^i$ and integrate from $x$
to $x+1$. Reducing $pP_n(x)$ coefficientwise gives

$$
\sum_{1\le j\le(n+1)/p}
\frac{c_{jp-1}}j \big((x^p+1)^j-(x^p)^j\big).
$$

The polynomials multiplying $c_{jp-1}$ have distinct degrees in $x^p$
and leading coefficient 1, since $j<p$. The sum vanishes exactly when
every such coefficient vanishes. In the block expansion above we now
have $1\le a-r+i+1\le 2p-1$, so a surviving term still requires
$a-r+i+1=p$. For $a+b<p-1$ there is none. Otherwise take
$r=a+b+1-p$, which lies between 0 and $a$. The matching $i$ is $b$.
This contribution to $c_{(r+1)p-1}$ is unique and nonzero because
$f_b=1$ and $\binom ar\not\equiv0\pmod p$.

## Verification

From this folder with Lean 4.33.1 and Python 3.9 or later

```sh
lake exe cache get
sh reproduce.sh
python3 check_rows.py
```

- `CauchyRows.first_column` proves the divisibility by the constant
  denominator. `separation` proves the two opposite prime tests.
  `prime_witness` constructs the row for each prime and `unbounded`
  proves failures at arbitrarily large indices. The rational reductions
  and polynomial expansion are checked in Lean. The generating-function
  identification, quotient interpretation and additional two-digit
  criterion are written arguments.
- The independent script obtains the constant terms by series inversion
  and the other coefficients from $P'_n(x)=n F_{-1,n-1}(x)$. It checks
  rows 0 through 400, including the two-digit test for primes up to 401.
  It finds **177 failures** starting at $(n,D_n,C_n)=(15,48,16)$.
  Both endpoint denominator lists also matched T. D. Noe’s tables for
  [A006233](https://oeis.org/A006233/b006233.txt) and
  [A002790](https://oeis.org/A002790/b002790.txt) over these rows.

## Prior work

- The endpoint numbers and many of their congruences predate this
  question. See [F. T. Howard (1993)](https://doi.org/10.1007/978-94-011-2058-6_33)
  and [P. T. Young, sections 1 and 3](https://youngp.people.charleston.edu/Norlund.pdf).
  Young gives trace formulas and discusses Howard's fixed-remainder
  congruences. We make no priority claim for the separate endpoint
  congruences or the small numerical values.
- A [5 December 2026 note on A002790](https://github.com/globalskymail-ctrl/oeis-proofs/blob/3732689a12c192aab7731b5bcf7ecc1937386ecf/proofs/A000000-A009999/A002790.pdf)
  credited to ChatGPT in `globalskymail-ctrl/oeis-proofs` uses a related
  block reduction for $n+1=mp^r$, $1\le m<p$, $r\ge1$.
  The primes constructed here do not divide $n+1$. The separate
  divisibility question about $n+1$ in A002790 is left untouched.
- Searches on 28 December 2026 by the three entry numbers, Cauchy and
  Nörlund denominators and Bernoulli polynomial row LCM found no prior
  resolution of Lang’s comparison or statement of this missing-prime
  family. Independent review remains open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
proof, formalization and independent check.
