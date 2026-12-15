# Two-input decoder tests at 32 symbols

The later unrestricted [all-field theorem](https://github.com/sarveshkapre/discoveries/tree/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-lower-bound/upstream) grew out of these finite obstructions. These two family exclusions are written results with rational arithmetic checks. The underlying annihilating-matrix inequality is [in Lean](PencilRank.lean).

**Why a single small quotient has limited reach.** In dimension \(m\), take one copy of each nonzero vector of \(\{0,1\}^m\). For each target coordinate \(b\), use \(e_b\) as a singleton and pair all remaining vectors differing only at bit \(b\). Subtracting the two vectors in each pair gives \(e_b\). These disjoint recoveries simultaneously supply the \(N=2^{m-1}\) diagonal entries for that target, over every field. Repeating the dictionary works for every multiple of \(N\), at width \((2-2^{1-m})N\) for a decoder of size \(N\) (the same ratio after repetition). Thus an argument that discards all but one fixed-dimensional quotient cannot demand a uniform factor greater than two on its surviving positions. To push the leading constant past three, relations among different quotients or a growing-dimensional obstruction deserve attention.

## Exact capacity on a two-dimensional restriction

Take two rational inputs \(x,y\). After erasing positions zero on both, each column is a nonzero point of a two-dimensional space and determines a projective direction. For a nonzero projected target \(z=(x_b,y_b)\), let \(R\) be the retained count, \(M\) the number in direction \(z\), and \(B\) the largest count in any other single direction (zero if there is none). The largest identity matrix recoverable for this target on the entire input pencil is

$$
\min\{\lfloor(R+M)/2\rfloor,\ R-B\}.
$$

The first bound follows from \(LHD=0\) for the diagonal of an annihilator of \(z\). It has rank \(R-M\), and \(L,D\) both have full decoder rank \(n\). Applying Sylvester twice gives \(2n\le R+M\). For the second bound, take a form killing a largest other class and nonzero at \(z\). At most \(R-B\) positions remain to sum to an invertible matrix.

For achievability, each of the \(M\) target positions gives one diagonal coordinate by itself. Any pair in different remaining classes spans \(z\) and gives one more by a linear combination. For \(T=R-M\) remaining positions the maximum number of disjoint such pairs is \(\min(\lfloor T/2\rfloor,T-B)\). If the largest class is a majority, pair each outsider with it. Otherwise list the colors in contiguous runs, and pair positions spaced \(\lceil T/2\rceil\) apart for the first \(\lfloor T/2\rfloor\) positions. These positions have different colors and no index is reused. The decoders act on separate diagonal coordinates. This attains the expression, even though general decoders may overlap.

For a target with \(x_b y_b\ne0\), let \(s_x,s_y\) be the two live counts. Among their common live positions at most \((s_x-n)+(s_y-n)\) can have \(y(v_i)/x(v_i)\ne y_b/x_b\). This is the first bound rearranged. In particular two tight words, each using exactly \(n\) reads, must have the same normalized read ratio at every shared position.

## Three masks separating packets of sizes 2, 4 and 4

Write the frequency group as \(H_1\times H_2\times H_3\), with sizes \(2,4,4\), in any binary linear coordinates. Suppose the three rational Walsh spectra have the form \(a(\xi)\prod_p f_{jp}(\xi_p)\). The common factor is arbitrary. An exact decoder is impossible even when each four-point factor couples its two bits arbitrarily.

If \(a\) vanishes, a single-frequency input is unreadable. Otherwise assign one packet to each mask. Choose the Fourier input to be \(1/a\) times the product of the reciprocal assigned factors. For an assigned factor with a zero, use a nonzero function supported at that zero instead. This kills that block entirely. Every other block has at most \(32/|H_p|\) live reads since its assigned packet cancels. The three upper bounds add to 32. Consequently a zero in any local factor disproves decoding by assigning it to its own mask. We can henceforth use reciprocals everywhere.

For *each* assignment, the input \(x\) is nonzero and therefore all three bounds must be tight. In a block assigned packet \(p\), the read profile is nonzero at all shifts with coordinate \(p\) zero and vanishes elsewhere. Its Fourier transform on the complementary coordinates is nowhere zero, since it is the product of nowhere-zero local ratios. Thus for no nonzero complementary translation \(h\) is that profile proportional to its translate. This follows by Fourier transformation, since a nontrivial translation has both signs on the dual group. If \(x_b,x_{b+h}\) were both nonzero, the exact two-input test for \(x\) and its translate would require their read ratio to be constant on this entire block support. Consequently the support of \(x\) projects injectively onto packet \(p\). This holds for all three packets.

Swap the assignments of two packets and keep the third fixed. The new input \(y\) is a convolution of \(x\) with a kernel supported on those two packets. Its Fourier multiplier is the product of the two switched single-packet mask ratios (one for each packet). Each ratio has a Walsh transform nonzero at every shift on its packet. Indeed, in an assignment giving that packet to its denominator mask, the numerator mask sees that ratio there, and its full product profile must attain its entire allowed support. The convolution kernel is therefore nonzero at every position on both switched packets. In each occupied fiber of the unchanged packet, \(x\) has just one point, so \(y\) has at least \(2\cdot4\) points in that same fiber. But the support of \(y\) must also project injectively onto the unchanged packet. This contradiction completes the proof.

## An affine moment curve with arbitrary corruptions

At \(n=32\), suppose the three Walsh spectra agree, away from at most one frequency \(p\), with \(a(\xi)(1,\lambda(\xi),\lambda(\xi)^2)\), where \(\lambda=c_0+\sum_{i=1}^5 c_i\chi_i\) is affine in the five bit characters. All three values at \(p\) can be chosen arbitrarily. A zero of the common factor at a clean frequency immediately gives an unreadable input. Translate frequency by \(p\) and absorb the signs into the \(c_i\), so the exceptional frequency is now zero. This modulation changes individual column scalings and translates neither the projective test nor the existence of a decoder.

Use inputs \(x_j\) with spectrum \(1/a\) on \(\chi_j=-1\) and zero elsewhere. On that face put \(A_j=c_0-c_j\) and \(B_j=A_j^2+\sum_{i\ne j}c_i^2\). Ignoring the common normalization, the three live profiles on the other four bits are given by these Walsh coefficients.

| Mask | Constant | Singleton \(i\ne j\) | Pair \(i,k\ne j\) |
| --- | --- | --- | --- |
| \(1\) | 1 | 0 | 0 |
| \(\lambda\) | \(A_j\) | \(c_i\) | 0 |
| \(\lambda^2\) | \(B_j\) | \(2A_jc_i\) | \(2c_i c_k\) |

Each profile is duplicated with opposite sign when the \(j\)-th shift bit changes. Each word has at most \(2(1+5+11)=34\) live reads. If some \(c_i=0\), choose \(j\ne i\) to get fewer than 32. If some \(A_j=0\), the corresponding word also has fewer than 32. Assume neither degeneracy occurs.

When \(c_j\ne c_k\), compare these two face inputs. Their inner product is positive by Parseval because their spectra have product \(1/a^2\) on their nonempty intersection and zero elsewhere. Thus some target has both entries nonzero. At least seven common reads have ratio one. These are the constant of mask one, the three singletons of mask two outside \(j,k\), and the three pairs of mask three outside \(j,k\). A successful decoder must use target ratio one, as at most four mismatches are allowed.

But the constant of mask two differs and all three common singleton coefficients of mask three differ, giving four disagreements already. For \(c_0\ne0\), \(B_j-B_k=-2c_0(c_j-c_k)\ne0\) gives a fifth. For \(c_0=0\), compare mask three at shift \(e_j\). Its values are \(-\sum_i c_i^2\) and \(-2c_jc_k\), which differ since the three other coefficients are nonzero. All five positions are live on both words. If all five \(c_i\) are equal, take the affine frequency plane with bit pairs \((1,2),(3,4)\) each of weight one and bit five zero. It avoids zero and \(\lambda\) is constant there. Use input spectrum \(1/a\) on this plane and zero elsewhere. Each block then has at most eight live reads, again contradicting the support bound.

For \(n=2^d\ge32\) the spectra can disagree with this affine moment family on any **strictly fewer than \(n/16\)** frequencies and the obstruction persists. Partition into 32-point faces by fixing \(d-5\) bits. At least one face has at most one bad point. Apply the preceding witnesses supported on that face. Walsh reads repeat \(n/32\) times, with a common sign per copy. Both the allowed number of disagreements and the proved count scale by this same number. The positive inner product and the constant-plane argument also persist. The conclusion permits arbitrary correlated common scalings and arbitrary replacement triples at the bad positions.

## Exact controls

Run the first-party checker in this folder.

    python3 -I check_pencils.py

The two-input capacity agrees with exhaustive disjoint matching on 1,024 multiplicity patterns. The known \(n=4\) decoder passed 3,240 pairs. At \(n=32\) the dense perturbed moment example has 32 distinct projective profiles. Its previous fixed quartic test has a zero evaluation row. Both new inputs use 34 reads, but together their 41 retained positions include just seven on the target line, giving capacity 24. The checker evaluates all 96 original shifted columns by dot products. It also checked 630 bounded coefficient configurations up to permutations, including 16 constant-plane cases and 124 cases using the two-input test. For the packet example every assignment uses exactly 32 reads. A translated pair has capacity 24. [Checker](check_pencils.py)
