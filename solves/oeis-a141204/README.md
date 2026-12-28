# Six limits for Hanna’s coupled complementary sequences

Paul D. Hanna asked on 21 June 2008 for the growth rates of two increasing sequences $X,Y$ of positive integers. Put $U=2X+Y$ and $V=X+Y$, term by term. Each of $(X,U)$ and $(Y,V)$ partitions the positive integers. Start with $X_1=Y_1=1$ and take the least available values.

The question is repeated in [A141204](https://oeis.org/A141204), [A141205](https://oeis.org/A141205), [A141206](https://oeis.org/A141206) and [A141207](https://oeis.org/A141207). The last entry’s comment names itself as its complement. We use its definition, consistent with the other three entries and all four tables. In particular $V$ complements $Y$.

Let $q,r$ be the least positive real zeros, respectively, of

$$1-4t+2t^2+2t^3,\qquad 2-4t+t^3.$$

**All six limits hold.** Both roots are irrational, and

$$
\left(\frac{X_n}{n},\frac{U_n}{n},\frac{Y_n}{n},\frac{V_n}{n},
\frac{X_n}{U_n},\frac{Y_n}{V_n}\right)
\longrightarrow
(1+q,1+1/q,1+r,1+1/r,q,r).
$$

## Proof

At step $n$ take the next integers larger than the previous $X,Y$ values that avoid all earlier $U,V$ values, respectively. Both new sums increase and exceed their partners. Thus no later sum can duplicate an earlier partner. Every skipped integer already occurs in its complement. Conversely, the partitions force those choices. A skipped smaller integer could never be supplied by a future sum.

Write $A=1+q$, $B=1+r$, $C=2A+B$, $D=A+B$. We will use

$$qC=A,\qquad rD=B.$$

To verify the branch, take $r$ between $0.53$ and $0.54$ by the sign change and set $q=1-r-r^2/2$. Substitution using $r^3=4r-2$ gives both equations and the first cubic, with $0<q<0.4$. The cubics decrease from zero argument up to $0.4$ and $0.54$, respectively. A rational $r$ would be an integer by the monic cubic. A rational $q$ would make $r=1/q-2-2q$ rational.

**The inverse gap.** Adjoin a zero at index zero in all four sequences. For either pair $(W,Z)$, counting the values through $W_n$ gives

$$W_n=n+k,\qquad Z_k<W_n<Z_{k+1}.$$

Since $Z_k\ge 2k$, both $X_n,Y_n$ are at most $2n$. Applying the upper gap to $Y_j=j+\ell$ gives $j+\ell<4(\ell+1)$, hence $4j\le 3Y_j+3$. For the $X$ gap we have $3k<n+k$. For the $Y$ gap we have $k+(4k-3)/3<n+k$. In particular **both** indices $k,k+1$ are at most $4n/5$ for $n\ge32$.

**The error estimate.** Set $H(0)=32$ and $H(n)=32+\log_{5/4}n$ for $n\ge1$. We claim

$$|X_n-An|\le A H(n),\qquad |Y_n-Bn|\le B H(n).$$

For $n<32$ this follows from the coarse bounds. Induct simultaneously. At either gap endpoint $j$, the induction hypothesis applies with $H(j)\le H(n)-1$. Because the coefficients in both sums are positive, the same estimate holds for the corresponding $Z$ with its slope $M=C$ or $D$. With $h=H(n)$ this sandwiches the gap as

$$M(k-h+1)\le Z_k<n+k<Z_{k+1}\le M(k+h).$$

Multiply through by $s=q$ or $r$. Using $sM=1+s$ and cancelling $sk$ gives

$$-(1+s)h < k-sn < (1+s)(h-1).$$

This closes the induction because $W_n-(1+s)n=k-sn$. Divide by $n$. The allowance is sublinear, and the two sum limits and the two ratios follow by the slope equations.

## Verification and provenance

Run here with Lean 4.33.1 and the pinned mathlib dependency.

```sh
lake exe cache get
sh reproduce.sh
python3 check_gaps.py
```

[The Lean file](A141204.lean) constructs the sequences (`greedy_pairs`), identifies the roots (`slopes_exist`), and proves the two error estimates (`discrepancy`) and all six limits (`full`) for **any** increasing pairs with the specified partitions. Kernel replay uses only the standard Lean axioms. The Python check uses a separate marked-array construction and compares all 420 rows of each of Hanna’s four linked tables via normalized digests. It also checks the two exact gap identities and the index bound through one million. No numerical approximation enters the proof.

[Source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A141/A141204.seq). On 28 December 2026 the four entries, their identifiers and cubic constants, searches for complementary partitions and greedy asymptotics, GitHub proof collections, Left to Solve, Crossref and DataCite revealed no earlier proof of this coupled limit statement. Hanna supplied the predicted constants, equations and tables. The argument here supplies convergence and the logarithmic estimate. Historical priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
