# Fixed points of the least multiplicative matching

[Rémy Sigrist’s A294370](https://oeis.org/A294370), dated 29 October 2017, asks for the lexicographically earliest sequence of distinct positive integers with $a(2n)=3a(n)$. Its proposed fixed set is correct. **Only 1 and 6 are fixed.**

For integers $1<i<j$, let $f_{i,j}$ be the earliest injection of positive integers satisfying $f_{i,j}(in)=j f_{i,j}(n)$. Its complete fixed set is

$$
\bigcup_{q\ge0}\{n\in\mathbb Z:qj<n<(q+1)i\}
$$

together with $ij$ exactly when $j=i+1$. This holds even when the bases have a common divisor. Interchanging them gives the inverse and hence the same fixed set. Equal bases give the identity.

## The greedy matching

With rank $k$ starting at zero, set

$$
u_b(k)=k+1+\left\lfloor\frac{k}{b-1}\right\rfloor.
$$

Writing $k=(b-1)q+r$ with $0\le r<b-1$ gives $u_b(k)=bq+r+1$. These are exactly the positive nonmultiples of $b$ in order. Repeated division therefore gives each positive integer a unique representation $b^e u_b(k)$.

Sigrist describes the matching for coprime bases. For arbitrary bases the formula is still

$$
f_{i,j}\big(i^e u_i(k)\big)=j^e u_j(k).
$$

Uniqueness gives the inverse by reversing the bases. To verify lexicographic minimality, compare with any other injection satisfying the same rule up to its first differing input. At a multiple of $i$, the output is forced by an earlier input. At $u_i(k)$ any smaller candidate has form $j^e u_j(l)$ with $l<k$. The competitor already sends $u_i(l)$ to $u_j(l)$, so it must send $i^e u_i(l)$ to that candidate. These inputs are distinct by uniqueness, hence the smaller choice is impossible. This also handles a collision that would only occur in the future.

## Comparing bases

The key inequality, for $b\ge2$, is

$$
b\,u_b(k)\le (b+1)u_{b+1}(k),
\quad\text{with equality precisely when } k+1=b.
$$

Put $a=\lfloor k/(b-1)\rfloor$ and $q=\lfloor k/b\rfloor$. Since $k<(q+1)b\le(2q+2)(b-1)$, we have $a\le2q+1$. Hence

$$
ba\le k+a\le k+2q+1\le k+1+(b+1)q.
$$

This is the required inequality after expanding. Equality forces $q=0$, then $a=1$ and $k=b-1$. Conversely these values give equality.

At exponent one, a tie between bases $i<j$ thus requires $j=i+1$, since two adjacent comparisons cannot both be equal for the same rank. The unique tie occurs at $k=i-1$ and gives $i(i+1)$. Every exponent above one makes the comparison strict, by multiplying the two positive sides by $i^{e-1}<j^{e-1}$ respectively.

At exponent zero, a value $n$ must be a nonmultiple of both bases at the same rank. Equivalently $\lfloor n/i\rfloor=\lfloor n/j\rfloor=q$ and neither divides $n$. These are exactly the displayed open intervals. For $(i,j)=(2,3)$ only $q=0$ contributes an integer, namely 1. The exponent-one tie adds 6.

## Verification

Run in this directory.

```sh
lake exe cache get
sh reproduce.sh
python3 check_chains.py
```

[A294370.lean](A294370.lean) extends every sequence by zero at zero. `PowerMatching.inverse`, `admissible` and `earliest` verify the construction. `adjacent`, `classify` and `fixed` prove the general comparison and classification. `sigrist` states the exact result for all positive inputs. The replay checks axioms and runs `leanchecker`.

[check_chains.py](check_chains.py) uses an independent greedy construction. At a free input it tests collisions by stripping all factors of the output base from the candidate. It matches the 66 and 67 published terms of the two entries by digest, and compares fixed sets for the 342 ordered pairs of distinct bases from 2 to 20 through input 2,048.

## Sources and scope

[The original entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A294/A294370.seq) credits Sigrist with the sequence, the coprime matching and the fixed-point observation. [A294371](https://oeis.org/A294371) is its inverse. We prove the fixed-point assertion and extend the comparison to every pair of bases. Searches by identifiers, functional equation and fixed points on 28 December 2026 found no prior resolution. Independent review pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
