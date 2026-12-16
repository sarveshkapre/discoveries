# Checks of the word transfer

For [A331562](https://oeis.org/A331562), [Bajaj's reduction](https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/A331562UniformRationalDiagonal.md) gives the determinant ratio. [Incrediblez7's formalization](https://github.com/lefttosolve2/open-math-agents/pull/178092) also uses last departures. [The general proof by @antanairesis](https://github.com/lefttosolve2/open-math-agents/blob/a927c766fca0c4eb0cf215e133b25ef7815a20d9/proofs/oeis-a331562.lean) handles the supported coefficient congruences for all levels. These separate calculations document our finite checks. The sharp singular-run theorem uses neither enumeration nor this reduction.

## Counting by directed cut crossings

Fix a positive number `N` of copies of each letter. A nonempty word with
start `s` and end `t` is a walk on the looped path. Reverse the word to
assume `s <= t`. At the cut between letters `i` and `i+1`, let
`a_i` be the number of leftward crossings. The number of rightward
crossings is `a_i + [s <= i < t]`. The net crossing is determined by the
endpoints. Since every vertex is visited, `a_i >= 1` on cuts outside the
endpoint interval and `a_i >= 0` inside it. Use zero for the cuts beyond
the two outer vertices.

At vertex `i`, the total number of departures is `N - [i = t]`.
The number of loops is this total minus both crossing counts out of
`i`. For each vertex different from `t`, its last departure points
toward `t`, since an exit in the other direction would require a return
through `i`. After removing that forced exit, every vertex has `N-1`
destinations left to arrange. If the remaining non-loop counts are
`ell` (left) and `rho` (right), its outgoing list has weight

```text
W(ell, rho) = choose(N-1, ell) * choose(N-1-ell, rho).
```

The weight is zero if a count is negative or they sum to more than
`N-1`. Each tuple of local lists with the above crossing counts gives
one word. Start at `s` and consume list entries in order until stuck.
The edge imbalances force that stopping vertex to be `t`. The unused
edges now have balanced in- and out-degrees. A vertex with an unused exit
has an unused last exit toward `t`. Its neighbor towards `t` must have
an unused exit too by balance. Iterating reaches `t`, where the walk
already exhausted the list. Thus every edge was used, and the local
departure counts together with the terminal visit give exactly `N`
copies of every symbol.

## Finite certificates for selected scales

Keep states `0,1,2` for cuts before, inside, and after the endpoint
interval, together with the leftward crossing count at the cut. The
phase change `0 -> 2` allows coincident endpoints. The change `0 -> 1`
has weight two to include the reverse with opposite endpoint order.
Each transition at a vertex applies `W` after removing the indicated
last exit. The final vertex requires the outgoing phase 2 with zero
crossings.

For an internal cut, the largest crossing count in phase 0 is `N`,
in phase 1 it is `N-1`, and in phase 2 it is `N-1`. The respective
lowest counts are `1,0,1`. This gives a transfer matrix of size
`3N-1`. With initial row vector `v` and terminating column vector `w`,
the row count for `d >= 2` is `v T^(d-2) w`. Thus the difference for
columns `M,N` satisfies a monic recurrence of order at most
`3(M+N)-2` over any modulus, by applying Cayley–Hamilton to the direct
sum of the two transfers. Checking rows through `3(M+N)` suffices for
all rows at those specific two columns.

[verify.py](verify.py) compares the transfer against independent literal
word enumeration and the first 66 OEIS entries. It then uses the
recurrence bound to certify every row for each selected finite triple
`(p,r,n)`.

## Uniform first power

Use Bajaj's $F=N/D$ for the complete word language, where
$D=\det(I-AX)$, $N=\det(I-(A-J)X)$, $A$ is the looped-path
adjacency matrix, and $J$ is all ones. Both polynomials are
multiaffine. Let $C_q$ send the coefficient at $q\mathbf m$ to
the coefficient at $\mathbf m$, dropping all other monomials.
Over $\mathbb F_p$, Frobenius gives
$$
C_p(F)=\frac{C_p(ND^{p-1})}{D}.
$$
The numerator on the right is multiaffine. For a subset $S$ of
letters, the only way to obtain $\prod_{i\in S}x_i^p$ in the product
of $p$ multiaffine factors is to use $\prod_{i\in S}x_i$ in every
factor. Its resulting coefficient is $N_S D_S^{p-1}$, where
$N_S,D_S$ are the signed principal minors.

The components induced by $S$ are intervals, and the determinant
of an interval of length $k$ follows
$\delta_k=\delta_{k-1}-\delta_{k-2}$ from
$\delta_0=\delta_1=1$. Thus $D_S=0$ or $\pm1$. In the former case
there is a component of length $2\bmod3$. On that component, the
truncation of $(1,-1,0,1,-1,0,\ldots)$ lies in the kernel of $A_S$
and has sum zero. Extending it by zero to the rest of $S$ gives a
nonzero vector in the kernel of $A_S-J_S$ and implies $N_S=0$.
Consequently $N_S D_S^{p-1}=N_S$ in every prime field. This proves
$C_p(F)=F$ modulo $p$ for every number of letters and all
multiplicity vectors, including unequal entries.

## Finite certificate for a fixed prime and level

Fix a modulus $p^t$ and a scale $q=p^u$, including $q=1$. Set
$D_q=D(x_1^q,\ldots,x_d^q)$ and $E_q=D_q-D^q$.
Each coefficient of $E_q$ is divisible by $p$, by iterated
Frobenius, so $E_q^t=0\bmod p^t$. Multiply the expansion of
$1/(D_q-E_q)$ by $N D^{q-1}$ to get
$$
F D_q^t =
N D^{q-1} \sum_{j=0}^{t-1} E_q^j D_q^{t-1-j}\pmod{p^t}.
$$
Every variable has degree at most $qt$ on the right. Cartier
extraction gives $C_q(F)D^t$ with degree at most $t$ in each
variable. For scales $p^r,p^{r-1}$, use $t=3r$ and subtract
the two identities. To prove equality of the whole series, it
suffices to verify their coefficients at inputs
$\mathbf m\in\{0,\ldots,3r\}^d$. Indeed, multiplying by $D^{3r}$
uses only smaller coordinates for each coefficient. The product is
then identically zero, and $D^{3r}$ has constant term 1.

A word's nonempty support must be a single interval of letters.
Thus the zero coordinates either force both coefficients to vanish
or reduce to a shorter path. It suffices to check multiplicities
in the finite alphabet $\{1,\ldots,3r\}$ at every path length.
The last-exit transfer works for unequal multiplicities by using
the local copy count at each vertex. For the two scaled transfers,
form their direct sum and give their terminating maps opposite
signs. Starting from the two initial states, build a spanning
module for all reachable prefix vectors under the finite alphabet.
At each retained vector, check that every termination gives zero
and that every continuation lies in the same module.

[certify.py](certify.py) keeps one normalized vector for each pair
of leading coordinate and $p$-adic valuation of the leading
residue. A second vector with the same pair reduces using the first
one and advances to a later coordinate. This process terminates
because the number of pairs is finite. It checks closure and
vanishing of the terminating maps using exact modular arithmetic.
The selected prime and level then hold for all path lengths and
all multiplicity vectors.

The [run log](replay.txt) gives the exact levels and transition counts. For each prime and level this uses the ordinary word transfer. The separate option for supported monomials is not used in these counts.

### An alternative transfer at five

The fast C++ check uses Pascal's triangle modulo the required power of five.
For a given side let a, b, c be the three incoming rows. At the current
letter with N copies, the vertex matrix M has entry W(i,j) from the
counting argument. The first outgoing row at j+1 is (aM) at j.
The second at j is ((2a+b)M) at j. The third at positive j is
((a+b+c')M) at j, where c'(i)=c(i+1). At j=0 this last product gives
the terminal value. This combines phases before matrix multiplication.
The high and low terminal values must agree at every transition.
The two programs use the same pivot convention. At r=3 the C++ check
reproduces the archived Python count of 2,337 spanning vectors and
21,033 exact transitions. At levels one and two both checks are short.
