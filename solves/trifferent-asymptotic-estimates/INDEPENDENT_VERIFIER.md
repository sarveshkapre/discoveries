# Why the independent rational-product checker is sound

[products.py](products.py) was implemented independently of the
authors' logarithm-enclosure routine. It imports neither that routine nor
their certificate replay. Its proof-checking path uses only Python integer
arithmetic and `fractions.Fraction`.

## From logarithms to rational products

At a rational vertex with rational positive witnesses, every coefficient in
the inequality is rational. Write it as

\[
L=\sum_{i=1}^s a_i\log q_i,
\qquad a_i\in\mathbb Q,\quad q_i\in\mathbb Q_{>0}.
\]

Choose a positive integer \(K\) clearing every denominator of \(a_i\).
Then

\[
L<0\quad\Longleftrightarrow\quad
\prod_i q_i^{Ka_i}<1.
\]

Every exponent is an integer. A negative exponent is handled by replacing
the corresponding positive rational with its reciprocal. Thus there is no
transcendental evaluation in the checker.

The common factors in a cell are \(A(z),R_2(x;t),R_3(x;t),g,t_j\).
At a vertex the remaining factors are \(h_s/(z_sx_s)\) with exponent
\(Kh_s\), omitting coordinates where \(h_s=0\). These are exactly the
terms in equation (6) of `PARAMETER_REFINEMENT.md`, with its rate penalty. The implementation includes \(10^9/(10^9-1)\) with weight one among the common factors. Thus the product test proves \(\exp(B_j+c_j e\log g)<1-10^{-9}\) with \(c_2=4,c_3=8\), and hence the claimed strict logarithmic margin.

## Upward dyadic arithmetic

A pair of integers \((m,e)\), with \(m>0\), represents the positive
dyadic \(m2^e\). A positive rational is converted to a dyadic upper bound
by integer ceiling division. To control mantissa size, the normalizer
replaces

\[
(m,e)\quad\text{by}\quad
(\lceil m/2^s\rceil,e+s).
\]

The represented number can only increase. Multiplication first computes
the exact integer mantissa product and adds exponents, then normalizes
upward. Consequently multiplication of positive upper bounds remains an
upper bound. Binary repeated squaring has the same property by induction
on its ordinary powering algorithm. The mantissa precision is 256 bits. It only affects the running time and tightness of the bound.

For a final positive dyadic \(m2^e\), let \(b\) be the bit length of
\(m\). Since \(2^{b-1}\le m<2^b\), the exact integer test
\(b+e\le0\) is equivalent to \(m2^e<1\). If that test passes, the
underlying exact rational product is also strictly below one.

The checker never accepts by a floating-point tolerance. Coarse rounding
could reject a valid certificate, but cannot accept an invalid inequality.

## Geometry, domains, and polynomial inputs

The checker independently builds a trie of subdivision paths. Each internal
node must have exactly the two children corresponding to opposite endpoint
replacements along the same edge. No leaf can be an ancestor of another.
Starting from the specified closed simplex, exact rational midpoint
bisection therefore proves complete coverage, including all boundaries.
The compact representation omits all derived vertex arrays.

Every excluded cell is tested against a freshly evaluated necessary cut,
using the actual rational parameters. Every retained witness must have the
correct dimension, positive entries, and the required tilt direction.

Polynomial evaluations are exact rational evaluations. The checker also
checks table normalization, state symmetry, and collision faces. The coefficient proof uses the recurrence in [Bhandari and Khetan, Appendix A](https://arxiv.org/html/2611.33212v1). Fix the first row with the specified symbol counts. Sorting the nine triples of remaining counts identifies states related by a symbol permutation. Choose the next symbol of the first row with positive count. Place one symbol in each other row, allowing exactly the choices in which at least two of the three match. The exponent records the equality pattern. The all-zero state contributes one. This counts each ordered pair of remaining rows once, because the order of the fixed first row can be permuted without changing the polynomial. Counts fit in 128 unsigned bits, being at most nine to the power 28.

The two other multiplicity profiles range over all distinct permutations. Weight the sorted states by their frequencies. The collision face with the last two rows identical gives the pair histogram. The C++ implementation uses its own recurrence and the Python code checks a reference digest for every coefficient including zeroes. The digest is computed in lexicographic order of the sorted initial triples. Each line has a zero-based case number, the 27 integers of the triples, the frequency, and the coefficients in lexicographic order of exponents. All integers are decimal, with single spaces and a final LF per case. The reference digests summarize the authors’ ancillary tables. The degree-12 check is a control and the bound uses degree 14 only.

## Witness files

The basis for this adaptation is the Bhandari–Khetan construction, subdivision paths and witnesses ([v1](https://arxiv.org/abs/2611.33212v1), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The parameter changes and further subdivisions are described in [the argument](PARAMETER_REFINEMENT.md). Each published file stores the mathematical paths and new dyadic witnesses. All old floating point estimates, reconstructed vertices and cut labels have been omitted. Each witness was rounded up to a dyadic rational with relative change at most 2^(-39). This proximity is irrelevant for soundness since the test uses the new values directly.

- The SHA-256 values in [hashes.json](hashes.json) cover the decompressed ASCII text, including the terminal newline.
- Each line starts with the path as a string of digits in groups of three. Each group gives two zero-based vertex indices in increasing order and one bit. Replace the endpoint selected by that bit with their midpoint.
- A line containing just the path must be excluded by a common violated cut. Other lines contain the coordinates of z, then x, then the distance tilts. Each coordinate is an integer mantissa followed by a signed integer exponent and means the mantissa times the corresponding power of two. The pair has five such coordinates, the triple eleven.
- The product checker also tests the first moment and all simplex partitions. Thirty pair vertices and 49,968 triple vertices passed. The machine check uses no floating point operations in the inequalities.

The code is separate from the Lean port-count and parameter lemmas. It verifies numerical certificates under the counting and entropy arguments in the accompanying note.
