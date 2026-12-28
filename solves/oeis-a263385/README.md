# Why the two-column counts are squares

[R. H. Hardin’s A263385](https://oeis.org/A263385) asks for permutations of the cells of an $(n+1)\times 2$ rectangle in which every cell moves Manhattan distance exactly two. Each label is distinct. We prove the recurrence marked empirical and show that its order **13 is minimal**, even if a proposed shorter recurrence may ignore any finite prefix.

Let $B_m$ count permutations $\pi$ of $m$ rows with $1\le|\pi(i)-i|\le 2$ at every row. This is the known [A033305](https://oeis.org/A033305). Then

$$a_n=B_{n+1}^2.$$

The published indexing starts at $n=1$. The same definition gives $a_0=0$. The first six listed counts are $1,4,16,36,169,576$.

## The bijection

Color the rectangle as a checkerboard. A distance-two move preserves color. Each color has just one cell per row. Within a color, a one-row move changes column and a two-row move stays in the same column. Both have distance two, and there are no other choices. Thus the two restrictions are permutations of the stated kind, and any two such permutations combine uniquely. The colors are distinguished, so the pair is ordered.

## Counting one color

For completeness we derive the known recurrence for $B$ from the permutations. For two increasing lists of the same length, count bijections whose matched labels differ by one or two. Swapping the lists inverts the bijections. Translating both lists preserves the count.

Let $X_m$ use the first $m$ labels of $0,2,3,\ldots$ on one side and $1,2,3,\ldots$ on the other. Matching 0 to 1 or 2 gives, respectively, $B_{m-1}$ and $X_{m-1}$ after translation and possibly swapping the sides. Hence $X_m=B_{m-1}+X_{m-1}$ for $m\ge2$.

For $B_m$ with $m\ge4$, classify the permutation by the image and preimage of 0. Remove those two matches.

| Image of 0 | Preimage of 0 | Remaining count |
|---|---|---|
| 1 | 1 | $B_{m-2}$ |
| 1 | 2 | $X_{m-2}$ |
| 2 | 1 | $X_{m-2}$ |
| 2 | 2 | $B_{m-4}$ |

In the last row both lists start $1,3,4,\ldots$, forcing the swap of 1 and 3. Subtracting successive identities and eliminating $X$ gives

$$B_{m+5}=B_{m+4}+B_{m+3}+B_{m+2}+B_{m+1}-B_m,\qquad (B_0,\ldots,B_4)=(1,0,1,2,4).$$

## Recurrence and lower bound

Write $E$ for forward shift. Hardin's proposed identity is $P(E)a=0$ with

$$P(x)=x^{13}-5x^{11}-15x^{10}-35x^9-25x^8-5x^7+5x^6+25x^5+35x^4+15x^3+5x^2-1.$$

For a direct proof, express $B_{n+6},\ldots,B_{n+14}$ as linear forms in $B_{n+1},\ldots,B_{n+5}$ using the five-term rule. Substituting their squares into $P(E)a$ cancels every coefficient. The lemma `hardin` spells out the forms and checks the polynomial identity.

Suppose $C(E)a$ vanishes eventually for a nonzero polynomial $C$ of degree $k\le12$. This sequence also satisfies the recurrence $P$. Since its constant coefficient is $-1$, the zero tail propagates back to index zero.

Now form $g_n=\sum_{i=0}^{12}u_i a_{n+i}$ with

```text
u = (443386, 1436307, 3186178, 4932875, 2886353, 78008, -1770455,
     -4286007, -4593738, -1898879, -566341, 38040, 114249)
```

The first twelve values of $g$ vanish and $g_{12}=1824$. This short certificate can be checked using just $a_0,\ldots,a_{24}$. Shifts commute, so $C(E)g=0$. At $n=12-k$ this gives 1824 times the leading coefficient of $C$ equal to zero, a contradiction. This proves minimality over the rationals. The argument concerns homogeneous linear recurrences with constant coefficients.

## Reproduce

From this directory with Lean 4.33.1 and Python 3 run

```sh
lake exe cache get
sh reproduce.sh
python3 check_strip.py
```

[Lean](A263385.lean) proves the count, recurrence and lower bound without importing any table. In `CheckerboardMoves`, `moves` and `square` prove the bijection, `expand`, `initial` and `single` establish the one-color count, and `hardin` and `minimal` settle the order. The latter quantifies over integer coefficients, which suffice after clearing denominators. [Check.lean](Check.lean) audits the seven targets. The shell script also runs `leanchecker`.

The [independent check](check_strip.py) sweeps the actual strips, tracking occupied destinations and discarding states that leave a cell unreachable. It uses neither recurrence to generate counts. To reproduce the comparisons with all 210 [grid values](https://oeis.org/A263385/b263385.txt) and 1,001 [one-color values](https://oeis.org/A033305/b033305.txt), pass the directory containing those two b-files to `python3 check_strip.py`. It checks the edition hashes before comparing.

## Sources and scope

Hardin introduced [A263385 on October 16, 2015](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A263/A263385.seq). We use the dimensions and label range corrected by Gregory Morse on December 9, 2026. See also [A263389](https://oeis.org/A263389). N. J. A. Sloane’s [A033305](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A033/A033305.seq) credits Max Alekseyev with the displacement description on July 9, 2006. That sequence and its recurrence are prior work. [Georg Fischer’s jOEIS implementation](https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a263/A263385.java) marks the two-column recurrence conjectural.

Searches on December 28, 2026 by these identifiers and by city-block displacement, grid permutations, permanents and squares found no earlier proof of this recurrence or its minimality. Historical priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
