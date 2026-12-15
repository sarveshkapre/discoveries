# Dense dictionaries invariant under binary translations

The [subsequent matrix-decoding result](THREE-BLOCKS.md) rules out generic rational triples at every binary size from 32 and a separate family with unbounded spectral diversity.

Let \(G=(\mathbb F_2)^d\), \(n=2^d\). The dictionary contains the \(n\) translates of each of \(k\) rational functions \(f_j:G\to\mathbb Q\), for width \(kn\). These are actual target-transitive dictionaries: translating the targets permutes the terms within each block. Independent scalings of the individual nonzero terms can be absorbed in their decoders. A symbol \(x\in\mathbb Q^G\) is an input to the first linear forms, and the factors on the other two inputs are arbitrary. These results concern the [two-block model](https://users.cs.duke.edu/~br148/riffle-rank.pdf).

## What a constant number of masks requires

Write \(\chi_\xi(a)=(-1)^{\xi\cdot a}\) and let \(\widehat f_j(\xi)=\sum_a f_j(a)\chi_\xi(a)\). Use the same transform for \(x\). The read at translate \(t\) in block \(j\) is

\[
n^{-1}\sum_\xi \widehat x(\xi)\widehat f_j(\xi)\chi_\xi(t).
\]

Every nonzero \(x\) must give at least \(n\) nonzero reads, since some requested coordinate \(x_b\) is nonzero and the live terms must sum to \(x_b I_n\). This necessary condition permits arbitrary overlapping decoders.

At each frequency color the tuple \((\widehat f_1(\xi),\ldots,\widehat f_k(\xi))\) by its projective class: tuples that are nonzero scalar multiples get the same color. An all-zero tuple immediately fails the support test by using that one frequency. Let \(L\) be the number of colors and let \(h\) be the least power of two strictly greater than \(k\). Exact decoding requires

\[
n\ \le\ (h-1)L^h. \tag{1}
\]

**A monochromatic affine subspace gives a witness.** Suppose one color contains a translate \(A=\xi_0+W\) of a linear space with \(h\) elements. Write each tuple on \(A\) as \(c_\xi v\) with fixed \(v\ne0\). Set \(\widehat x(\xi)=1/c_\xi\) there and zero elsewhere. Its inverse transform is nonzero. Every block of translates can be live only at \(t\in W^\perp\): summing the character over \(A\) gives zero off that annihilator, by pairing points with a translate that changes the sign. There are at most \(kn/h<n\) live positions in the whole dictionary.

**Counting affine subspaces.** A color class has density \(\delta\ge1/L\). For \(j\) independent *samples* of directions (allowing linear dependence), let \(P_j\) be the probability that every vertex of the resulting affine cube is in the class, with uniform random base point. Conditional on the first \(j\) directions, the last direction makes the two base points independent uniform samples. Thus \(P_{j+1}\ge P_j^2\) by the mean-square inequality, and \(P_j\ge\delta^{2^j}\). The probability that the directions are linearly dependent is at most \((2^j-1)/n\), by exposing them in order. With \(2^j=h\), violating (1) produces a monochromatic cube with linearly independent directions, giving the required affine subspace.

For flat nonzero signed Walsh spectra, including translates of Boolean bent functions, independent block scalings give \(L\le2^{k-1}\). Hence \(d\le\log_2(h-1)+h(k-1)\), which forces width \(\Omega(n\sqrt{\log n})\) within this family. Constant overhead is impossible. A varying nonzero scalar common to all masks at each frequency also cancels. The constant-magnitude Fourier property is the established definition of a bent function. [Bent spectra](https://backend.orbit.dtu.dk/ws/files/238022555/09291395.pdf)

## Stronger bound for quadratic signs

Suppose the spectra have the form \(a(\xi)c_j(-1)^{q_j(\xi)}\) with a common nowhere-zero rational function \(a\), nonzero constants \(c_j\), and binary quadratic polynomials \(q_j\). After absorbing the first phase into \(a\), there are at most \(k-1\) nonconstant relative phases. Then

\[
d\le k\lfloor\log_2 k\rfloor .
\]

For each relative phase use its alternating polar form \(B(x,y)=q(x+y)+q(x)+q(y)+q(0)\). Starting with dimension \(i=0\), the space of vectors orthogonal to the current space for all these forms has dimension at least \(d-(k-1)i\). Whenever \(d>ki\), extend by a vector outside the current space. Alternation ensures the enlarged space is still totally isotropic for every form. This gives a common \(W\) of dimension at least \(\lceil d/k\rceil\). Each relative phase on \(W\) is affine linear. Choose \(\widehat x=1/a\) on \(W\) after the normalization, zero elsewhere. In each block the surviving translates occupy one coset of \(W^\perp\). Thus \(n\le kn/|W|\), proving the bound. This class requires width \(\Omega(n\log n/\log\log n)\).

At \(n=64\) the checker constructs a rational input on which three dense translation blocks of 64 terms give only \(16+16+16\) live reads. It computes the actual dot products against the original translated columns.

## A denominator obstruction even with arbitrary rational spectra

Normalize each nonzero rational seed by one scalar to a primitive integral seed and absorb its old scale in its decoder. Let \(D\) be a common denominator of the resulting target-dependent matrix entries \(M_{bu}\). For each odd prime \(p\nmid D\), equation (1) of [the general lower-bound note](SHORTENING.md) reduces to a valid decoder over \(\mathbb F_p\). The Walsh transform remains invertible and the affine-space proof above works over that field. The number of nonzero projective profiles is at most \(1+p+\cdots+p^{k-1}\).

In particular every odd prime with \(n>(h-1)(1+p+\cdots+p^{k-1})^h\) must divide \(D\). This conclusion holds for unrestricted rational seed coefficients in this translation model, including inputs with large or unbounded spectra. It constrains denominator growth but allows a rational construction to use different denominators at each size. At \(n=1024\), two blocks are impossible in characteristic three. The checker exhibits a four-point frequency plane and verifies every read modulo three for dense integral seeds with four projective colors.

## A control that meets the distance requirement

At \(n=8\) the checker builds two fully dense rational translation blocks, verifies all 12,870 maximal minors, and gets a length-16 code of minimum distance nine. Thus it passes every scalar support test (which requires eight). Nevertheless six chosen columns and the requested target \(e_0\) span a hyperplane avoiding each of the ten other columns, as checked by ten nonzero determinants. Applying shortening leaves ten positions when sixteen would be needed. This is an explicit reason to test matrix decoding even for dictionaries with excellent distance.

The remaining construction question includes three unrestricted rational translation blocks, with the number of projective profiles growing with \(n\). For \(k=3\), (1) requires at least \((n/3)^{1/4}\) profiles, and the modular constraint also applies. Full rational decoding is open. These statements impose no symmetry conditions on the decoders.

## Full permutation symmetry has quadratic cost

There is also a simpler answer for the stronger symmetry that preserves the multiset of projective dictionary columns under *every* target permutation. For \(n\ge8\) its minimum width, even allowing arbitrary decoders, lies between \(\binom n2\) and \(n\lceil n/2\rceil+\lfloor n/2\rfloor\). Both have leading term \(n^2/2\), and the upper construction is fully dense.

For the lower bound, a nonconstant column with all but one value equal has an orbit of size \(n\). Every other nonconstant projective column has an orbit of size at least \(\binom n2\). To see this, normalize to fixed Euclidean length, so that only sign can identify two permutations. Without a sign identification, for a multiset with largest multiplicity between two and \(n-2\), the possible positions of the most frequent value already give \(\binom n2\) choices or more. All-distinct entries give \(n!\) choices. With a sign identification the nonzero entries occur in opposite pairs. If their total number \(t\) is between two and \(n-2\), the supports alone suffice. For \(t=n-1\) or \(n\), the distinct supports and positive-sign subsets give at least \(\binom nt\binom{t}{t/2}/2\) possibilities. For \(t=n\) even, \(\binom n{n/2}/2\ge\binom n2\) from \(n=8\) onward (divide the two sides at consecutive even sizes). For \(t=n-1\) even and \(n\ge9\), the extra support factor \(n\) suffices.

Below \(\binom n2\) only constant and one-exception orbits could occur. On input \(e_i^*-e_j^*\), constants vanish and exactly two positions per one-exception orbit survive, counting repeated orbits separately. The support requirement forces at least \(\lceil n/2\rceil\) such orbits, already exceeding the proposed width.

For the upper bound put \(S=\sum_i x_i\) and \(L_i=(n-1)x_i-S\). Store \(\lceil n/2\rceil\) copies of each \(L_i\) and \(\lfloor n/2\rfloor\) copies of \(S\). A fixed target uses the copies in disjoint groups: one group of all \(L_i\) with \(i\ne b\) recovers \(-(n-1)x_b\), while a group \(L_b,S\) recovers \((n-1)x_b\). There are \(n\) such groups in total. Assign a distinct diagonal output position to each group and divide by its signed coefficient; every position in the dictionary has a rank-at-most-one decoder. This construction permits independent decoders and has no zero coefficients in any first form for \(n\ge3\).

## Replay

Run **python3 -I check_walsh.py** in this folder for the exact controls. See [the replay record](replay.txt) for the rank and dimension lemmas. These lemmas passed Lean 4.36.0 and leanchecker. The affine counting, quadratic, and modular arguments above are written proofs. [Exact checker](check_walsh.py) · [Lean lemmas](WalshSupport.lean)
