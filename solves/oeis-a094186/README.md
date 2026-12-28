# The prefix word A094186 has no limiting density

Start with `01`. Append the first letter, then the first two letters, then the first three, and so on, always reading from the beginning of the word constructed so far. Let $S(n)$ count the ones among the first $n$ letters.

Benoit Cloitre’s [A094186](https://oeis.org/A094186), dated 7 May 2004, suggests a limiting average beginning $0.34\ldots$. In fact

$$
\liminf_{n\to\infty}\frac{S(n)}n\le0.353
\quad\text{and}\quad
\limsup_{n\to\infty}\frac{S(n)}n\ge0.359.
$$

**There is no limit.** The bounds separate two subsequences. The exact extreme limits are not determined here.

## The argument

Write $B(k)=2+k(k+1)/2$. At this index we have just copied the first $k$ letters. Every $n\ge2$ is uniquely $B(k)+r$ with $0\le r\le k$. For a signed discrepancy $D(n)=aS(n)+bn$, put $Q(n)=\sum_{j=1}^nD(j)$. Copying prefixes gives

$$
D(B(k)+r)=D(2)+Q(k)+D(r).
$$

We use this identity twice. First, a short finite calculation gives an estimate through a large index $V$. Then a quadratic inequality carries that estimate from $V$ to $B(V)$ indefinitely.

### Propagation

Call $(m,V)$ admissible for $D$ if $m\ge1$, $V\ge4000m$ and

$$
2mD(j)\le(6m-6)j+V\qquad(0\le j\le V).
$$

At the endpoint this implies $D(V)\le3V$. In both applications $D(1),D(2)\le1000$.

**Claim.** If $(m,V)$ is admissible, so is $(2m,B(V))$.

For $2\le n=B(k)+r\le B(V)$ we have $r\le k\le V$. Sum the old estimate over $1,\ldots,k$ and apply it once more at $r$. As $4mD(2)\le V$,

$$
4mD(n)\le(12m-12)(n-2)+(2k+3)V.
$$

The last term is at most $6B(k)+B(V)$. Indeed six times the difference between this bound and $(2k+3)V$ is

$$
2(3k-V)^2 + V(V-15)+18k+84\ge0.
$$

Since $B(k)\le n$, this proves $4mD(n)\le(12m-6)n+B(V)$. The cases $n=0,1$ follow directly and $B(V)\ge2V$. Thus the claim yields unbounded admissible endpoints by iteration.

### Starting the induction

Use the following two choices with $m=1$ and $V=B(B(h))$.

| $D(n)$ | $h$ | $V$ | $u$ | $v$ |
|---|---:|---:|---:|---:|
| $1000S(n)-350n$ | 35 | 200,030 | 2,000 | 80,000 |
| $362n-1000S(n)$ | 110 | 18,650,780 | 10,000 | 8,000,000 |

For each $0\le j\le h$, Lean checks four inequalities

$$
D(j),Q(j)\le u,\qquad
Q(B(j)),\ Q(B(j))+jD(B(j))\le v.
$$

They require only the first $h$ letters. To see this, $D(B(j))=D(2)+Q(j)$ and

$$
Q(B(j)+r)=Q(B(j))+rD(B(j))+Q(r)
\quad(0\le r\le j+1).
$$

The case $r=j+1$ computes the next block total. For $0\le r\le j$, the part linear in $r$ attains its maximum at one of the checked endpoints.

Consequently $D(k)\le1000+2u$ and $Q(k)\le v+u$ for $k\le B(h)$, including the initial indices. Applying the first copying identity once more gives

$$
D(n)\le2000+3u+v\le V/2 \qquad(0\le n\le V).
$$

This is admissibility at $m=1$. The propagated bounds $D(V)\le3V$ in the two rows yield the stated low and high means.

## Reproduction

Run here with Lean 4.33.1 and the pinned mathlib dependency.

```sh
lake exe cache get
sh reproduce.sh
python3 check_prefixes.py
```

[The Lean module](A094186.lean) constructs the letters (`start`, `copy`), verifies the short certificates by kernel reduction, proves the propagation step, and derives `low`, `high` and `no_density`. The two finite checks use `decide +kernel`. No external data is needed.

The Python check appends literal prefixes and exhausts both full starting intervals. Its maximum deviations are 78,500 and 7,664,128. It matches the 10,000 entries in each of Robert Israel’s [letter table](https://oeis.org/A094186/b094186.txt) and [position table](https://oeis.org/A267379/b267379.txt), and all eleven power-of-ten counts recorded by Alex Ratushnyak in 2012.

## Scope and attribution

[Source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A094/A094186.seq). [A267379](https://oeis.org/A267379) records the ones’ positions. Hiroaki Yamanouchi’s 2016 observation in [A267381](https://oeis.org/A267381) gives unbounded runs of zeros, which alone would allow a positive limiting density. Searches on 28 December 2026 for the identifiers, prefix construction, initial word, frequency and convergence question included GitHub, Left to Solve, OEIS, Crossref, DataCite and the web. No earlier resolution of this average was found. Historical priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
