# The mean of Cloitre’s cyclic filling sequence

The [letters A082846](https://oeis.org/A082846) and [their partial sums A082847](https://oeis.org/A082847) define the same limit problem. Benoit Cloitre conjectured on April 14, 2003 that the mean tends to a constant greater than two and suggested 2.07…

**The limit exists and lies in $[2.0943093717,2.0943093718]$.** It is the unique root in that interval of

$$Q(X)=X^5-X^4-X^3-2X^2-X-1.$$

Thus the inequality holds and the suggested decimal needs correction.

## Reading the rule

Let $S_k$ be the sum through position $k$. The seed is 123. As in [Cloitre’s worked example](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A082/A082846.seq), apply $a(S_k)=a(k)$ starting at $k=3$. Earlier application at $k=2$ would demand $a(3)=2$, contradicting the seed. Position 6 is therefore 3 and positions 4 and 5 are filled cyclically with 1 and 2.

For $k\ge4$, let $x=a(k-1)$ and $y=a(k)$. From the previous anchor to the next, output the $y-1$ cyclic successors of $x$ followed by $y$. The distance is $y$ because $S_k-S_{k-1}=y$. This determines the word uniquely since $S_{k-1}\ge k+2$.

## Replace successive pairs

Write $xy$ for an edge with source $x$ and destination $y$. Recording the edges crossed by each output block gives this substitution $\sigma$.

| Input | Output edges |
|---|---|
| 31 | 31 |
| 12 | 12 22 |
| 23 | 23 31 13 |
| 22 | 23 32 |
| 13 | 12 23 33 |
| 32 | 31 12 |
| 33 | 31 12 23 |

Starting just after 123 the first three edges are $B=(31,12,23)$. Each substituted edge has the same endpoints as the input. The entire edge stream is $B,\sigma B,\sigma^2B,\ldots$ because removing its first three edges gives its substitution. Read destinations to recover letters. The proof of `anchors` checks this construction against the cyclic filler formula.

## Bound the error on a whole substituted edge

For a single edge $e$ let $L_k(e)=|\sigma^k e|$. The sum of its destination letters is $L_{k+1}(e)$, by the length of each entry in the table. Checking the seven rows through depth six gives

$$L_{k+6}+L_{k+2}+L_k=2L_{k+5}+L_{k+3}.$$

Indeed the check at $k=0$ extends to any $k$ by summing over the letters of $\sigma^k e$. The characteristic polynomial is $(X-1)Q(X)$.

Take a root $c$ in the stated interval, which exists by a sign change. Define $d_k=L_{k+1}-cL_k$. Divide the characteristic polynomial by $X-c$ to obtain $X^5+AX^4+BX^3+CX^2+DX+E$ with

$$A=c-2,\quad B=cA,\quad C=cB-1,\quad D=cC+1,\quad E=cD.$$

Then $d_{k+5}=-Ad_{k+4}-Bd_{k+3}-Cd_{k+2}-Dd_{k+1}-Ed_k$. The absolute coefficients are bounded by $0.1,0.2,0.6,0.24,0.48$ respectively. At $r=4/3$ one has

$$0.1r^4+0.2r^3+0.6r^2+0.24r+0.48<r^5.$$

The first five errors have magnitude below 1000 since lengths through depth five are at most 243. Induction now gives $|d_k|\le1000r^k$ for every edge.

## Handle cuts inside a block

For any word of edges define its error as destination sum minus $c$ times length. The error is additive. A prefix of $\sigma^{k+1}e$ contains at most three whole children at level $k$ and at most one partial child. By induction its absolute error is at most $9000r^{k+1}$ since $(3000+9000)r^k=9000r^{k+1}$. The same split bounds any prefix of $\sigma^k B$ by $12000r^k$. For $U_j=B\cdots\sigma^{j-1}B$, summation bounds every prefix error by $36000r^j$.

There is a stationary edge, 31. Assign it weight zero, assign 32 weight $1/2$, and give every other edge weight one. In each row the total weight of the output is at least $3/2$ times the input weight. In particular $|U_{k+1}|\ge(3/2)^k$ from edge 12 alone.

Choose $k$ so that $|U_{k+1}|<n-3\le|U_{k+2}|$. Including the first three letters adds error at most one, hence

$$|S_n/n-c|\le\frac{1+36000r^{k+2}}{(3/2)^k}\le65000(8/9)^k.$$

As $n$ grows, $k$ tends to infinity. This proves convergence and implies uniqueness of the root in the interval.

## Reproduce

```sh
lake exe cache get
sh reproduce.sh
python3 check_fill.py
```

[Lean](A082846.lean) checks the substitution, recurrence, polynomial bracket, arbitrary prefixes and convergence in `CyclicFill.answer`. `CyclicFill.unique` proves uniqueness in the bracket. Kernel replay uses standard axioms only. Python separately implements partial-sum anchors, compares one million letters to the substitution and checks the comma-joined data digests for all 89 letters and 65 [partial sums](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A082/A082847.seq). The million-letter sum is 2,094,308.

[The two-letter A082844](https://oeis.org/A082844) uses another filling rule. [Shallit’s paper on Cloitre’s sequence](https://arxiv.org/abs/2501.00784) treats A157196, where run sums determine a binary sequence. Searches by both target identifiers, the initial letters, Cloitre, the decimal and self-generating word means found no earlier proof of this limit. Historical priority and independent review remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
