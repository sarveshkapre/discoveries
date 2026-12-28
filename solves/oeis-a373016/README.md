# Sharp next-square gaps at every equality index

Claude H. R. Dequatre’s [A373016](https://oeis.org/A373016) (20 May 2024) asks for the least positive $k$ such that $B(n)+k$ is square, where $B(n)=3n^2+2n$ and $n\ge1$. Call this gap $a(n)$. Charles R. Greathouse IV proposed the bounds

$$
1\le a(n)\le \lfloor \sqrt{12}\,n\rfloor+3
$$

and conjectured on 21 May 2024 that both are sharp infinitely often. See the [version checked](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A373/A373016.seq).

**Both bounds are sharp.** Equality on the right occurs precisely when $B(n)$ is a square. The two sets of equality indices strictly alternate. To list them, apply the following map repeatedly and read the first coordinate after each step.

$$
(n,x)\longmapsto(7n+4x+2,\ 12n+7x+4).
$$

| Endpoint | Seed | First five indices |
|---|---|---|
| Upper | $(0,0)$ | 2, 32, 450, 6272, 87362 |
| Lower | $(0,1)$ | 6, 88, 1230, 17136, 238678 |

## The floor is decisive

Set $x=\lfloor\sqrt{B(n)}\rfloor$ and $t=\lfloor\sqrt{12}\,n\rfloor$. Then $n+1\le x\le2n$, and

$$
(2x-2)^2\le 4B(n)-8(n+1)+4 <12n^2.
$$

Hence $2x\le t+2$. By strict positivity of the required gap, $a(n)=(x+1)^2-B(n)\le 2x+1\le t+3$. Upper equality forces $x^2=B(n)$. Conversely, when $x^2=B(n)$,

$$
(2x-1)^2=12n^2+8n-4x+1>12n^2,
$$

so $t=2x-2$ and equality follows. The lower equality means exactly that $B(n)+1$ is square.

## Why the two lists are exhaustive

For $e=0,1$, the equation $x^2=B(n)+e$ is equivalent to $(3n+1)^2-3x^2=1-3e$. The displayed map multiplies $(3n+1)+x\sqrt3$ by $7+4\sqrt3$, preserving this equation. The inverse sends $(n,x)$ to

$$
(7n+2-4x,\ 7x-12n-4).
$$

For $n\ge6$ both coordinates are nonnegative. Squaring the required inequalities reduces them to $(n-2)^2\ge16e$ and $3n^2+2n+49e\ge16$. Also $4x>6n+2$, so the first coordinate strictly decreases. For $1\le n<6$ the only solution is $(n,x,e)=(2,4,0)$, which descends to $(0,0)$. At $n=0$ the only seeds are those in the table.

The forward map increases the first coordinate at every step. It turns weak ordering of the first coordinates and strict ordering of the second into strict ordering of both. Apply this to the three initial pairs $(0,0),(0,1),(2,4)$ to get the interlacing for all positive indices.

## Prior work and scope

Robert Israel identified the lower hits in the December 2026 entry with the positive terms of [A122770](https://oeis.org/A122770), already known to be infinite. The upper indices are twice the familiar [A098301](https://oeis.org/A098301) numbers, as the first coordinates satisfy $n_{j+2}=14n_{j+1}-n_j+4$ starting from 0 and 2. These Pell sequences predate this submission. [Ivan Grigin’s formalization](https://github.com/IvanGrigin/oeis-lean-proofs/commit/2fae30056612efe988f96ccc120c0bdf10c0b22f) addresses the separate fixed-point question.

The claim here concerns equality in the strict gap bound, including the upper endpoint and alternation. Searches on 28 December 2026 by identifiers, authors, the bound, Pell equations and the upper index sequence found no earlier proof of that sharpness classification. Independent review and historical priority remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof, formalization and checks.

## Reproduction

Run from this directory with the pinned toolchain and Mathlib revision.

```sh
lake exe cache get
sh reproduce.sh
python3 check_endpoints.py
```

[Lean](A373016.lean) proves the least-positive definition (`NextSquare.least`), both inequalities (`bounds`), upper equality (`upper_iff`), the exact lists (`upper_indices` and `lower_indices`), strict alternation (`interlace`) and hits beyond any cutoff (`sharp`). The shell script reports the axioms and replays the full module with `leanchecker`.

[The Python cross-check](check_endpoints.py) uses only integer square roots and scans every $n$ from 1 to one million. For the optional comparison, save [Israel’s table](https://oeis.org/A373016/b373016.txt) locally and run `python3 check_endpoints.py b373016.txt`. All 10,000 listed terms matched.

Submitted via the sunidhiashtekar account in [PR #210](https://github.com/sarveshkapre/discoveries/pull/210).
