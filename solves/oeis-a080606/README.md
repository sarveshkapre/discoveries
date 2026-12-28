# Where two Golomb rounding rules first fail

Benoit Cloitre’s [A080606](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A080/A080606.seq) and [A080607](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A080/A080607.seq) use even numbers and multiples of three, respectively. For spacing $d$ let $a_d$ be the nondecreasing sequence in which $di$ occurs $a_d(i)$ times. Indices start at 1. With $\varphi=(1+\sqrt5)/2$, put

$$F(x)=\varphi^{2-\varphi}x^{\varphi-1}.$$

The entries propose small integer corrections to the nearest integer to $F(dn)$. Here are the **first** failures. A correction means the true value minus the rounded prediction.

| Spacing | Allowed corrections | First failure | Actual | $F(dn)$ approximately | Nearest | Correction |
|---|---|---|---|---|---|---|
| 2 | $-1$ through $1$ | 665 | 104 | 102.440730 | 102 | +2 |
| 3, printed list | $-2$ through $1$ | 10 | 12 | 9.834161 | 10 | +2 |
| 3, symmetric list | $-2$ through $2$ | 155 | 51 | 53.506034 | 54 | −3 |

The list for spacing three includes $+1$ twice. Even if the last occurrence meant $+2$, the stronger allowance fails. These counterexamples concern the uniform rounding rules. They leave the asymptotic equivalents untouched.

## Exact sequence values

Let $E_0=0$ and let $E_i$ be the inclusive end of block $i$. For $i\ge1$ use

$$a_d(i)=d\left(1+\#\{1\le j<i:E_j<i\}\right),\qquad E_i=E_{i-1}+a_d(i).$$

Since the endpoints increase by at least $d$, no endpoint with $j\ge i$ can lie below $i$. Thus the count identifies the block containing $i$. This proves inductively that these endpoints generate exactly the self-describing sequence. For instance $E_{51}=664$ and $E_{52}=684$ for $d=2$. At spacing three, block 17 occupies positions 142 through 156.

## Avoiding floating-point decisions

Write $M(z,t,x)=z^{1-t}x^t$. At $x\ge2$ the expression is increasing in $z$ for $t\le1$ and in $t$ for $0<z\le x$, by writing it as $z(x/z)^t$. Squaring rational bounds for $\sqrt5$ gives

$$M(987/610,377/610,x)\le F(x)\le M(610/377,233/377,x).$$

To compare twice a bound $M(A/q,p/q,x)$ with an integer $c$, compare the integers

$$2^q A^{q-p} x^p \quad\text{and}\quad c^q q^{q-p}.$$

For allowance $[-b,a]$ and actual value $v$, the safe open interval for $2F(dn)$ is $(2v-2a-1,2v+2b+1)$. It suffices to test the lower inequality at the first point of a block and the upper one at the last point, truncating the last block immediately before the candidate failure. Monotonicity deals with the entire interior. The reverse strict inequality at the candidate proves failure. This handles every nearest-integer convention at a tie.

## All spacings

The extension with symmetric allowance $[-(d-1),d-1]$ fails at every spacing $d\ge2$. For $d=4,5,6,7$ the same finite test gives first failures at $17,26,31,43$, respectively. For $d\ge8$, the first block already supplies a witness at $n=d$, since $a_d(d)=d$. For $d=8$ the lower bound gives $2F(64)>31$. For $d\ge9$ it gives $F(d^2)>2d$, using

$$987^{233}d^{144}\ge987^{233}9^{144}>2^{610}610^{233}.$$

## Reproduction

```sh
lake exe cache get
sh reproduce.sh
python3 check_rounding.py
```

[Lean](A080606.lean) proves the block rule and enclosure, existence of a nearest integer, all three first-failure statements, and the extension to arbitrary spacing. The script prints axioms and runs `leanchecker`. [The Python check](check_rounding.py) independently expands whole runs and checks every preceding index, using tighter rational bounds for the nearest integers. Decimal arithmetic only proposes candidates. Pass Ivan Neretin’s two tables ([spacing two](https://oeis.org/A080606/b080606.txt), [spacing three](https://oeis.org/A080607/b080607.txt)) as local filenames in that order to repeat all 20,062 term comparisons.

## Comparison and attribution

Cloitre’s entries date to 25 February 2003. The sequence values were public. [Kevin Ryde’s development script](https://github.com/gitpan/Math-NumSeq/blob/0a00932745ad521facac675f792e587fd248dedf/devel/golomb-sequence.pl) already experiments with Golomb prediction errors and includes both estimators. Work on the [ordinary Golomb sequence](https://oeis.org/A001462) treats different run lengths. Searches on 28 December 2026 by both identifiers, counterexample indices, and generalized Golomb errors found no earlier statement of these exact failures or the all-spacing result. Independent review and historical priority remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
