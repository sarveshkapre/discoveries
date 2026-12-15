# When three dense translation blocks cannot decode

Let \(G=\mathbb F_2^d\), \(n=2^d\). Use all \(n\) binary translates of each of three rational seeds as the \(3n\) first factors of Rossman's two-block identity. For each target the remaining factors may be arbitrary, may overlap, and may change with the target. [Model and definition](https://users.cs.duke.edu/~br148/riffle-rank.pdf)

**For every \(n=2^d\ge32\), successful triples lie in a proper polynomial zero set in the \(3n\) rational seed coefficients.** In particular, a generic triple fails even if every entry is nonzero and every frequency has a distinct projective profile. A second result below excludes any fixed number of masks with bounded tensor-train width in a common bit order, even after a common spectral rescaling. A specially designed triple outside this second family could still work. The unrestricted rational \(O(n)\) question stays open.

## A necessary condition from the decoder

For one target, write the decoder as

\[
   L\operatorname{diag}(h(v_i))D=h(z)I_n
\]

for every message functional \(h\). Here \(z\) denotes the target and \(v_i\) the dictionary columns. Quotient by the span of any erased columns that excludes the target, and restrict \(h\) to that quotient. Keep \(R\) positions. In \(\mathbb Q^R\) form the space \(A\) of evaluations of all linear forms with \(h(z)=0\). A Schur power \(A^t\) is the span of coordinatewise products of \(t\) members of \(A\).

**Test.** For \(t\ge1\), if \(A^t=\mathbb Q^R\), a decoder requires \(2n^t\le(R-n)^t\).

Indeed, every retained position is nonzero on some vector of \(A\), so the rational space \(A\) contains a vector \(a\) nonzero everywhere. Avoid the finite union of the coordinate hyperplanes. Put \(H=A/a\), choose a functional \(g\) with \(g(z)=1\), and put \(Z=(g(v_i))_i/a\). All divisions here are coordinatewise. With \(U=\operatorname{diag}(a)\operatorname{im}D\), the decoder implies

\[
  \dim U=n,\qquad HU\subseteq\ker L,\qquad \dim\ker L=R-n .
\]

Indeed the equation at \(g\) forces \(D\) injective and \(L\) surjective. Also \(1\in H\), so \(L\) kills \(U\). On the other hand \(L\operatorname{diag}(Z)\operatorname{diag}(a)D=I_n\). Multiplication by \(Z\) is therefore injective on \(U\), and \(U\cap ZU=0\).

Choose a nonzero subspace \(X\subseteq U\) minimizing \(\rho=\dim(HX)/\dim X\). Thus \(\rho\le(R-n)/n\). The linear Plünnecke inequality gives \(\dim(H^tX)\le\rho^t\dim X\). Since \(H^t=\mathbb Q^R\), it contains \(1,Z\). Hence \(H^tX\) contains \(X\oplus ZX\), proving the test. It also suffices that \(Z\in H^t\) when a nowhere-zero \(a\) is available. [Lecouvey, Theorem 4.2](https://arxiv.org/pdf/1109.0134)

For completeness, take \(f(W)=\dim(HW)-\rho\dim W\). It is submodular because multiplication distributes over sums and \(H(W\cap Y)\subseteq HW\cap HY\). It is invariant under multiplication by units. It vanishes on \(X\) and is nonnegative on all its subspaces. For any unit \(c\), the same holds for \(cX\), so adding \(cX\) to any sum \(Y\) gives \(f(Y+cX)\le f(Y)\) by submodularity. Since \(1\in H\) over an infinite field, \(H\) has a basis of units. For example, replace each other basis vector by that vector plus a suitable multiple of \(1\). Thus each \(H^jX\) is a sum of unit multiples of \(X\) and has nonpositive deficit. Iteration gives the claimed inequality.

## A nonzero determinant at each binary size

Write the three translation matrices on the chart with invertible first block as \(B[I\ C\ D']\). Apply \(B^{-1}\) to all columns **and to the target**. Erase \(n-m\) of the normalized identity columns, retaining \(m\) coordinates and \(R=2n+m\) column positions. To prove generic failure it suffices to exhibit one rational triple for which the full-rank test succeeds and \((1+m/n)^t<2\).

For \(n\ge64\), retain the subgroup \(K\) of the first \(m=n/4\) coordinates in binary order (the two high bits zero). Choose a target \(e_b\) with \(b\notin K\), and take \(B=I+J\), where \(J\) is all ones. Since \(B^{-1}=I-J/(n+1)\), its restricted target is a nonzero constant. The \(m-1\) nontrivial Walsh characters of \(K\) form a basis of its annihilating functionals.

The surviving columns form nine translation orbits of size \(m\). There is one identity orbit, plus four cosets from each of \(C,D'\). For a nonzero character \(s\), its evaluation at shift \(u\) in orbit \(\ell\) is \(a_{\ell,s}\chi_s(u)\). The identity orbit has \(a_{0,s}=1\). All eight other lists \(a_{\ell,s}\) can be prescribed independently, since each is the Walsh transform of a separate seed restriction to a coset. The inverse transform is rational.

A degree-\(t\) monomial with multiset \(S\) of character indices has weight \(w=\bigoplus_{s\in S}s\). Walsh transforming the rows *within each orbit* isolates the columns of weight \(w\). For any indexing \(i(s)\) by distinct positive integers, set \(a_{\ell,s}=2^{\ell 4^{i(s)}}\) for \(0\le\ell\le8\). For \(t\le3\), different multisets give distinct positive nodes \(2^{\sum_{s\in S}4^{i(s)}}\) by base-four expansion. Nine monomials at each weight now yield an invertible nine-row Vandermonde matrix. The complete minor has rank \(9m=R\).

For \(t=3\) and \(m\ge16\), each nonzero \(w\) has the \(m-1\) different monomials \((s,s,w)\). At weight zero there are \((m-1)(m-2)/6\) triples of distinct nonzero characters with xor zero. Both counts exceed nine. Since \((5/4)^3=125/64<2\), the decoder is impossible. For \(n\ge128\), degree two also works. There are \(m-1\) squares of weight zero and \((m-2)/2\) pairs at each nonzero weight.

At \(n=32\) retain \(\{0,1,2,4,8,16\}\), take \(b=31\) and the same \(B\). The target-annihilating functionals are differences from the last retained coordinate. Let \(\lambda_i\) initially be the least residue of \(2^i\bmod101\), then set \(\lambda_0=1+\sum_i\lambda_i\) using the initial values. Use unnormalized Walsh transforms of \(\lambda,\lambda^2\) as the seeds for \(C,D'\). Degree four in the five difference coordinates gives exactly 70 monomials and 70 positions. The integer determinant is \(252\bmod1009\), while \(38^4<2\cdot32^4\). The checker computes the determinant over the integers and by separate modular elimination. This particular triple is dense and has 32 distinct projective spectral profiles.

To extend each witness to a generic triple, fix its erasure and its target. The entries of \(B^{-1}\) and the normalized other two blocks are rational functions of the original seeds. On a chart where one retained target coordinate \(z_l\ne0\), the functionals \(z_l e_i^*-z_i e_l^*\) for \(i\ne l\) form a basis of its annihilator. The rank of the degree-\(t\) evaluation is independent of the basis. Some full-size minor in that basis is nonzero at the witness. Clearing its denominators and multiplying by the chart conditions gives a polynomial nonzero there whose nonvanishing guarantees decoder failure. This argument permits arbitrary seed spectra and decoders. It does not decide an individual triple on which that polynomial vanishes.

### Consequence for generic dictionaries without translation symmetry

For a dictionary of width \(r\), the same erasure leaves \(R=r-n+m\). Fix \(n-m\) independent erased columns spanning a space that excludes the target. The surviving columns can be prescribed freely in its \(m\)-dimensional quotient. Project into the \(m-1\) coordinates seen by the target-annihilating forms. The points \(e_i\) and \(e_i+e_j\) for \(i<j\) give \(\binom m2\) independent quadratic evaluation rows. The singletons read the squares, and subtracting the two singleton rows from a pair reads its mixed monomial. Any \(R\) of these rows suffice if \(R\le\binom m2\). Perturbing the erased columns is allowed by the same nonzero-minor chart argument. Thus, if also \(R\ge n\) and \((r-2n+m)^2<2n^2\), generic width-\(r\) dictionaries fail. For every fixed \(2<C<2+\sqrt2\), take \(r=\lfloor Cn\rfloor\) and choose \(m=O(\sqrt n)\) large enough to satisfy the row count. This excludes generic dictionaries at those widths for all sufficiently large \(n\). A minimum-rank decomposition can be exceptional.

## Exceptional masks with separated bits

Write the \(k\) Walsh spectra as \(a(\xi)F_j(\xi)\), where \(a\) is any common nowhere-zero rational function. If each \(F_j=\prod_i g_{ji}(\xi_i)\) with nowhere-zero factors, partition the bits into sets \(I_j\). Choose the Fourier input \(\widehat x=1/(a\prod_j\prod_{i\in I_j}g_{ji}(\xi_i))\). In block \(j\) the spectrum of the reads is constant in the assigned bits. Hence that block has at most \(n\,2^{-|I_j|}\) nonzero reads. At least \(n\) live reads are required for a nonzero input, by the matrix rank of the output at one nonzero target coordinate. With three blocks and at least six bits, assigning at least two bits to each block violates this requirement. The checker realizes this with 64 different projective profiles.

The same principle applies to much richer masks. Suppose that for each consecutive segment of bits of a chosen length, fixing the other bits arbitrarily gives restrictions of \(F_j\) spanning dimension at most \(s\). Use disjoint segments of length \(\ell=\lceil\log_2(2s)\rceil\), with \(M=2^\ell\) points each. Give \(p\) segments to each block. On a segment assigned to block \(j\), choose \(c=\lfloor(M-1)/s\rfloor\) Walsh shifts. There is a nonzero rational function \(q\) on that segment whose product with **every** conditional restriction has zero coefficient at every chosen shift. This imposes at most \(sc<M\) homogeneous equations on \(M\) unknowns.

Use \(a^{-1}\) times the product of these functions over the disjoint segments as \(\widehat x\), taking the constant function on unused bits. This is nonzero. In a block, summing first over any one of its assigned segments kills a read that hits a forbidden shift on that segment, for every fixing of the remaining bits. Thus at most \(n(1-c/M)^p\) reads survive in that block. Since \(c/M\ge1/(2s)\), an exact decoder would require \(k(1-1/(2s))^p\ge1\) whenever \(kp\ell\le d\).

In particular, if every rescaled mask has a tensor train of bond dimension at most \(w\) in a common bit order, then \(s=w^2\) works. After fixing the exterior bits, contraction on the left and right of a segment expresses its restriction as a combination of at most \(w^2\) entries of its segment matrix product. Any fixed \(k,w\) therefore fail for all sufficiently large \(d\). The finite check includes three masks that are sums of two products across six four-bit groups. Their Fourier-input certificate gives at most 15,925,248 live reads at \(n=16,777,216\). This bound is calculated by factoring the exact local Walsh transforms.

## Verification and remaining question

Run the following in this folder. The Python checker uses integers, rational arithmetic, and modular elimination. Its dense \(n=4\) positive control decodes all 256 entries. Its \(n=64,128\) minors use ordinary translated columns and small lifted integer seeds. The proof for the infinite family uses the Walsh orbit and Vandermonde argument above.

    python3 -I check_three_blocks.py

Lean 4.36.0 and the Lean kernel checker replayed the abstract dimension submodularity, the sum-of-translates lemma and the iterated growth bound. All three depend on propext, Classical.choice and Quot.sound. The application to riffle decoding, the symbolic minor construction and the separated-mask theorems have written proofs. The end-to-end statement has a written proof. [Lean lemmas](DecoderGrowth.lean) · [Exact checker](check_three_blocks.py)

A specific remaining question is whether any three rational translation blocks at \(n=32\) survive **every** eligible shortening and admit actual rank-one decoders. One deficient minor only evades one rejection test. Other possible linear-width constructions can also use more than three blocks, different symmetries or no translation symmetry. Tomatotomata's upstream response concerns the previously published exponent-one theorem and reports a source and replay-record review. [Upstream reply](https://github.com/open-goat/pequalnp-proofs/discussions/26249#discussioncomment-19932628)
