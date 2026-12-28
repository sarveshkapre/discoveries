# First occurrence of each minimum Fibonacci seed sum

Let $I(x)$ be the least $u+v$ over pairs of nonnegative integers for
which the sequence $u,v,u+v,u+2v,\ldots$ contains $x$. Both initial
terms count. Allan C. Wechsler defined [A249783](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A249/A249783.seq)
on November 5, 2014. On November 13 Charles R. Greathouse IV asked
in [A246399](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A246/A246399.seq)
whether the first $x$ with $I(x)=m$ always exists and increases with $m$.

**Theorem.** For $m\ge1$, use $F_0=0,F_1=1$ and set

$$t=\min\{s\ge2:2F_{s+1}\ge m+3\},\qquad u=\min(m,F_{t+1}-1),\quad v=m-u.$$

Then the least such $x$ is

$$K(m)=uF_t+vF_{t+1}.$$

In fact $K(m)$ is already the least $x$ with $I(x)\ge m$.
The function $K$ is strictly increasing. For example, $m=8$ gives
$t=5$ and $(u,v)=(7,1)$, so $K(8)=7\cdot5+8=43$.

## A normal form for an optimal pair

Write $V_t(u,v)=uF_t+vF_{t+1}$. This is the term at position $t+1$
starting at position zero. We may restrict to $t\ge2$ because any
of the first three terms $x$ can also be written as $V_2(x,0)$ at
no greater cost.

For a positive value there is an optimal representation satisfying

$$0\le v<u<F_{t+1}.$$

If $u=0$, replace $V_t(0,v)$ by $V_{t+1}(v,0)$. If $0<u\le v$,
then $V_{t+1}(v-u,u)$ has smaller cost. If $u\ge F_{t+1}$,
replace the coefficients by $(u-F_{t+1},v+F_t)$ to reduce cost again.

Conversely, these inequalities guarantee optimality. At scale $t$,
every other pair $(a,b)$ for the same value satisfies $a\ge u$,
since $F_{t+1}$ divides $a-u$ by coprimality. Thus $b\le v$ and
$a+b\ge u+v$. An earlier scale has both weights at most $F_t$,
so its cost is at least $u+v$. A later scale is impossible.
Shifting it down repeatedly by
$V_{s+1}(a,b)=V_s(b,a+b)$ would produce a pair at $t$ with first
coefficient at most its second, contradicting $a\ge u>v\ge b$.

## The first hit

At scale $s$, a normal pair has sum at most $2F_{s+1}-3$.
Thus the displayed $t$ is the earliest possible scale for any cost
$p\ge m$, and our chosen pair there is normal. At scale $t$ any
normal pair $(a,b)$ of cost $p\ge m$ has $b\ge v$ because
$a\le F_{t+1}-1$. Its value is
$pF_t+b(F_{t+1}-F_t)\ge K(m)+(p-m)$.
At a later scale the value is at least $pF_{t+1}$, giving the same
inequality. Taking $p=m$ proves minimality. Taking $p>m$ proves
strict increase.

## Verification and related work

Chung, Graham and Spiro's [Slow Fibonacci Walks](https://arxiv.org/abs/1903.08274)
also uses consecutive Fibonacci coefficients. It maximizes the hitting
time for positive seeds. The present question minimizes the initial
sum with zeros allowed, then minimizes the value attaining that cost.
The entry [A286321](https://oeis.org/A286321) concerns positive products.
Searches by identifiers, seed objective and first occurrence on December
27, 2026 found no earlier proof of the first-hit assertion. Independent
priority and scope review is pending.

From this directory with Lean 4.33.1 and pinned Mathlib run

```sh
lake exe cache get
sh reproduce.sh
python3 check_walks.py
```

[Lean](A246399.lean) defines the walks recursively from both seeds.
`LeastSeed.formula` checks attainment and minimality, and
`LeastSeed.strictly_increasing` compares any two positive costs.
Replay includes the axiom report and `leanchecker`.

The Python check directly generates walks for all 501,500 ordered
seed pairs of sums 1 through 1000, retaining hits through 500,000.
It finds all first occurrences in that range, ending at 468,103.
With [Greathouse's table](https://oeis.org/A246399/b246399.txt)
as input, `python3 check_walks.py b246399.txt` matched all 1000 entries.
The table's SHA-256 was
`2be715eb9e4451a5c51aebfc5a5def9d2a525cc25b3daa5f4926a8361327cc7c`.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex derived the formula,
formalized the proof, wrote the exposition and ran the checks.

The original [pull request #172](https://github.com/sarveshkapre/discoveries/pull/172) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
