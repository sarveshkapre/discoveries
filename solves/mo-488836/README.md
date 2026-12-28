# When ascending sweeps give the proposed generating function

[MO 488836](https://mathoverflow.net/questions/488836) was asked by
user231922 on 4 March 2025. Let $a$ be a binary sequence indexed from 1
and let $b(k)$ be the position of its $k$-th 1, as the
[author clarified](https://mathoverflow.net/questions/488836#comment1274772_488836).
Start a vector of length $m$ with all entries 1. For $i=1,\ldots,m-1$,
visit $j=i+1,\ldots,m$ in increasing order. If $a(j-i)=1$, add the
current entry immediately to the left into entry $j$.

**Theorem.** Write $v$ for the result. The identities

$$
v_{n+1}-v_n=[x^n]\sum_k\frac{x^{b(k)}}{(1-x)^k},
\qquad 1\le n<m
$$

hold simultaneously if and only if the first $m-1$ bits have no adjacent
ones. Thus the proposed separation hypothesis is both sufficient and
necessary for validity at every length. The sum uses only existing marks,
so a finite set of ones also works. All series are formal.

## Counting the choices

Let $D(i,t)$ be slot $i+t+1$ after $i$ sweeps, for $t\ge0$.
The final value of slot $i+1$ is $D(i,0)$, since no subsequent sweep
touches it. The entries lie in a triangular region $i+t<m$.

During sweep $i+1$, a marked slot at distance $t+1$ reads the slot at
distance $t$. For $t=0$ that slot is outside the update range. Otherwise
separation guarantees that the previous update was skipped. Thus

$$
D(0,t)=1,\qquad
D(i+1,t)=D(i,t+1)+a(t+1)D(i,t).
$$

The right side counts length-$i+1$ walks that advance from $t$ to $t+1$,
or stay at $t$ if $a(t+1)=1$. Every walk of length $n-1$ has exactly one
extension by a final advance. Subtracting counts therefore leaves **walks
ending in a stay**.

If the final stay is at $b(k)-1$, the walk has made exactly $b(k)-1$
advances. Including the last stay accounts for $b(k)$ steps. Distribute
the remaining $n-b(k)$ stays, in order, over the $k$ marked sites visited.
Each site supplies a geometric factor. This gives the claimed summand
and the explicit coefficient $\binom{n-b(k)+k-1}{k-1}$ for $b(k)\le n$.

## Why one bad pair suffices

Let $P$ obey the displayed recurrence even for nonseparated bits.
The walk count still gives the proposed formal series. All entries of the
in-place algorithm stay positive and only increase, so $D\ge P$ by induction.
If $a(r)=a(r+1)=1$, the first sweep reuses the freshly increased neighbor
and $D(1,r)>P(1,r)$. The advance term carries this strict inequality to
$D(r+1,0)>P(r+1,0)$. Both runs start with their first slot equal to 1,
so their successive differences cannot all agree. Already the mask 11
gives differences $(1,3)$ in place of $(1,2)$.

## What Lean checks

[MO488836.lean](MO488836.lean) uses zero-based slots, sweeps and mask,
so `a t` in the code is $a(t+1)$ above. `sweep` reads its own preceding
output. Extending the vector to the right changes no earlier slot.
`GapSweeps.final` identifies the sweep at which a slot freezes.

The formal proof uses the algebraic version of the walk count.
`series a t l` sums over marked offsets $j<l$ from $t$, with power $x^j$
and one geometric factor per mark encountered through $j$. For this
series $H_{t,l}$, splitting off the first bit gives

$$
H_{t,l+1}=xH_{t+1,l}+a(t+1)(1+xH_{t,l+1}).
$$

Comparing coefficients yields the recurrence for
$P(n+1,t)-P(n,t)$. Multiplying by $x$ restores one-based powers.
`by_position` expresses the exponent of the geometric factor as the number
of marks through the given index. `denominators` clears its denominator.
`coefficient` allows any truncation including the requested degree.
`finite_criterion` and `iff_gap` give the two equivalences.

Run in this directory with the pinned Lean toolchain and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_sweeps.py
```

The independent program compares the literal nested loops with the binomial
sum for all 65,535 masks of length zero through 15. Exactly 4,179 match.
It also checks the first 1,000 coefficients of the question's square example.

The question, conjecture and square test are due to user231922. Pietro
Majer's comment elicited the indexing clarification. Searches on
28 December 2026 found no posted answer or earlier proof of the algorithmic
identity. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed
the proof, formalization and checks. Independent review pending.
