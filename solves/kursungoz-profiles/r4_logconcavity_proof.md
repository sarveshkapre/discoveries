# The size-four profile

The November 26, 2026 certificate JSON retains its original status field.
The December 15 paper and FourShape.lean describe the subsequent Lean checks.
The power-series identifications and combinatorial interpretation are in the paper.

## Statement

For every integer m>=0, set

    C_m(q) = sum_{t=0}^m [t+1]_q [t+2]_q [t+3]_q
           = sum_{k=0}^{D} a_k q^k,    D=3m+3.

Every interior coefficient log-concavity inequality is strict:

    a_k^2 > a_{k-1} a_{k+1},    1<=k<=D-1.

Therefore C_m and its reversal are unimodal. Under the reversed recurrence derived from Kurşungöz's Theorem 3, the reversal is exactly the polynomial for n_1=m, n_4=1, all other n_j=0.

The leading summand t=m is positive at every degree 0..D, so all coefficients on the support are positive.

## 1. A closed counting function

For d in {1,2,3}, define

    T_d(z) = sum_{s=0}^{floor(z/d)} binom(z-ds+2,2),   z>=0,
    T_d(z) = 0,                                     z<0.

For z>=0, write n=floor(z/d). Summing a quadratic gives

    T_d(z) = (n+1)(z+2)(z+1)/2
             - d(2z+3)n(n+1)/4
             + d^2 n(n+1)(2n+1)/12.                 (1)

The right side is a polynomial of total degree at most 3 in z,n. It also gives zero when n=-1, which handles the only negative argument appearing in the large-index residue chambers: T_3(-1).

## 2. The first region of C_m

Expand the product of three geometric sums:

    (1-q)^3 C_m(q)
       = (m+1)
         - (q+q^2+q^3) sum_{t=0}^m q^t
         + (q^3+q^4+q^5) sum_{t=0}^m q^(2t)
         - q^6 sum_{t=0}^m q^(3t).                  (2)

For 0<=k<=m+1, none of the upper summation cutoffs affect the coefficient. Hence

    A_m(k) = (m+1)binom(k+2,2)
             - sum_{h=1}^3 T_1(k-h)
             + sum_{h=3}^5 T_2(k-h)
             - T_3(k-6)                            (3)

equals a_k. Thus every log-concavity minor centered at 1<=k<=m uses only (3).

### 2a. Centers k=1,2,3,4,5

Set m=k+x with x>=0. The minors are, respectively:

    3x^2+11x+11,
    6x^2+28x+41,
    10x^2+55x+106,
    15x^2+84x+189,
    21x^2+159x+444.

They are strictly positive for every x>=0.

### 2b. Centers k>=6

Write k=6(v+1)+r, 0<=r<=5, v>=0, and m=k+x, x>=0. For each of a_{k-1},a_k,a_{k+1}, every floor in (1) is now an affine function of v. Substitution into (3) makes the log-concavity minor a polynomial in v,x.

All six polynomials have nonnegative coefficients and positive constants. Their constant terms, in residue order r=0..5, are

    661, 1099, 1716, 2553, 3324, 5130.

The complete expansions are the six `C_early_large` records in `r4_lc_certificates.json`. For illustration, the r=0 polynomial is

    219v^4 + 84v^3 x + (2337/2)v^3
    + 18v^2 x^2 + (693/2)v^2 x + 2320v^2
    + 45v x^2 + (937/2)v x + (4061/2)v
    + 28x^2 + 208x + 661.

This proves strict log-concavity at all centers 1<=k<=m.

## 3. The middle region is strictly concave

Assume m>=1. Put

    S_k = a_k - 2a_{k-1} + a_{k-2}.

By (2), S_k is the coefficient of q^k in the numerator of (2) divided by 1-q. For

    m+2 <= k <= floor((3m+3)/2)+1,

we count the cumulative terms in that numerator.

The three negative first-sum counts total at least 3m+2: at k=m+2, two are m+1 and the third is m; at larger k they can only increase.

For the positive second-sum counts, the t<=m cutoff is inactive throughout this range. With

    H(k) = sum_{h=3}^5 max(0, floor((k-h)/2)+1),

one has, for k>=3,

    H(k) <= (3k-7)/2.

This is equality for odd k and an excess of 1/2 in the bound for even k. The last negative count is

    R(k) = floor(k/3)-1 >= (k-5)/3,

also with an inactive upper cutoff; k>=3 ensures it is nonnegative. Combining the counts gives

    S_k <= (m+1)-(3m+2)+(3k-7)/2-(k-5)/3
        = (7k-12m-17)/6
        <= (1-3m)/12 < 0.                          (4)

Consequently a_{k-1},a_k,a_{k+1} form a strictly concave triple whenever

    m+1 <= k <= floor(D/2).

Since a_{k-1}>0,

    a_k^2-a_{k-1}a_{k+1}
      = (a_k-a_{k-1})^2 - a_{k-1} S_{k+1} > 0.    (5)

This covers the entire middle region without an assumption of global unimodality.

## 4. Reverse the remaining region

Write

    B_m(q) = q^D C_m(q^-1) = sum_j b_j q^j.

Reversing each summand gives

    B_m(q) = sum_{s=0}^m q^(3s)
                        [m-s+1]_q [m-s+2]_q [m-s+3]_q.

Its numerator is

    (1-q)^3 B_m(q)
       = sum_{s=0}^m q^(3s)
         - (q^(m+1)+q^(m+2)+q^(m+3)) sum_{s=0}^m q^(2s)
         + (q^(2m+3)+q^(2m+4)+q^(2m+5)) sum_{s=0}^m q^s
         - (m+1) q^(3m+6).                         (6)

For m>=1, throughout 0<=j<=ceil(D/2), this simplifies to

    b_j = T_3(j) - sum_{h=1}^3 T_2(j-m-h).         (7)

Indeed, the double-subtraction terms in (6) start at 2m+3, beyond the needed range. The first two geometric-sum upper cutoffs also begin beyond it.

Every remaining center k>floor(D/2) corresponds under reversal to

    1 <= j=D-k <= ceil(D/2)-1.                    (8)

Thus (7) applies to the entire triple at each needed center.

### 4a. Stable prefix: j<=m

For j<=m-1, all three coefficients equal T_3(j-1),T_3(j),T_3(j+1). At j=m, only the last coefficient is changed, to T_3(j+1)-1. Therefore the actual minor at j=m is the stable-prefix minor plus T_3(j-1)>0.

For j=1..5 the stable-prefix minors are

    3, 3, 13, 27, 27.

For j>=6 write j=6(v+1)+r with 0<=r<=5. The six stable-prefix minors are the following positive polynomials:

    r=0: 12v^4+72v^3+163v^2+165v+63
    r=1: 12v^4+84v^3+219v^2+252v+108
    r=2: 12v^4+84v^3+219v^2+252v+108
    r=3: 12v^4+96v^3+289v^2+388v+196
    r=4: 12v^4+108v^3+363v^2+540v+300
    r=5: 12v^4+108v^3+363v^2+540v+300.

These also appear as the `b_stable_large` certificate records.

### 4b. The rest: j=m+u, u>=1

For integer m,u, condition (8) is equivalent to

    m >= 2u-2.                                    (9)

This accounts for both parities of m: if m is odd, the smallest allowed odd integer is 2u-1. Also m>=1 is already assumed.

If u>=4, write

    u = 2v+4+s,             s in {0,1}, v>=0,
    m = 2u-2+3w+r,          r in {0,1,2}, w>=0.

These six chambers exhaust all u>=4 and all allowed m. Substituting (7) and (1), the minor b_j^2-b_{j-1}b_{j+1} becomes a polynomial in v,w. All coefficients are nonnegative and the constant terms, in order(s,r)=(0,0),(0,1),(0,2),(1,0),(1,1),(1,2), are

    445, 542, 807, 927, 1080, 1518.

The full expansions are the six `b_upper_large` certificate records.

For u=1,2,3, set m0=max(1,2u-2) and write

    m=m0+3w+r,    r in {0,1,2}, w>=0.

The resulting nine one-variable minors have nonnegative coefficients and positive constants, in order(u,r), of

    4,16,36; 36,53,107; 134,171,293.

These are the nine `b_upper_small` certificate records. Hence all remaining reversed minors are strictly positive.

## 5. Base case and coverage conclusion

For m=0, C_0=[2]_q[3]_q has coefficients(1,2,2,1), with its two interior log-concavity minors equal to 2.

For m>=1, every interior center is covered by precisely the following exhaustive ranges (overlap between proof methods is harmless):

1. C centers 1..m: Section 2.
2. C centers m+1..floor(D/2): Section 3.
3. C centers floor(D/2)+1..D-1, equivalently B centers 1..ceil(D/2)-1: Section 4.

All minors are strictly positive. This proves the theorem for every m>=0.

## 6. Why the certificates suffice

There are 32 exact polynomial certificate records:

-6 early large-index residue chambers;
-5 fixed small early centers;
-6 stable reversed-prefix residue chambers;
-6 large-u reversed chambers;
-9 small-u reversed chambers.

Each record supplies an explicit polynomial with rational coefficients, stored as integer coefficients divided by a positive integer scale. Every coefficient is nonnegative and every constant term is positive. These sign checks establish positivity on the entire nonnegative orthant, without a bound on m or the other variables.

`generate_r4_lc_certificates.py` obtains the expansions using exact SymPy algebra. A separate standard-library program, `verify_r4_lc_certificates.py`, verifies every identity independently using `fractions.Fraction` and exact integer arithmetic.

Why its finite identity grid is conclusive: after fixing the displayed residue class, every floor is affine in the free variables. Formula (1) has degree at most 3, so a log-concavity minor has degree at most 6 in each free variable. Equality of two such polynomials on the Cartesian grid {0,...,6} in each variable implies equality everywhere by repeated univariate polynomial interpolation. The verifier checks all 728 required grid points exactly, verifies the complete list of chambers, and checks positivity of every certificate coefficient and constant. This is verification of symbolic identities on unbounded parameter domains, not verification of the original conjecture only for finitely many m.

The final proof also needs the analytic counting inequality in Section 3 and the chamber-coverage reasoning above; the verifier explicitly states that scope.
