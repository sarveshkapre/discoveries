# Comparing reciprocal sums beyond order six

Local research certificate for [O’Bryant’s question](https://arxiv.org/pdf/2312.10910#page=12) at exponent 1. Sarvesh Kapre, with AI assistance from OpenAI Codex. This comparison concerns the greedy sequence starting at zero, with unordered sums allowing repetitions. It gives no priority claim or independent review. The new certificates are computational proofs in exact integer arithmetic. They have no Lean dependency or Lean verification.

## Verified orders

The single-gap records cover h = 7–16, 19–21, 23–29, 33, 34, 36, 58 and 88. The [complete progression proof](progression.md) covers every h ≡ 28 (mod 30), with the same rival for all 1 ≤ s ≤ 2. Combined with the earlier independent h = 3–6 calculations, this gives a continuous range through h = 16. All 25 records in finite.json passed the full coverage check. The closest certified margin is greater than 5.9 × 10⁻¹⁴ at h = 26.

## Replay

The files needed are `finite.json`, `check.py`, `cover.cpp` and `bits.cpp`. Use Python 3.10 or later with assertions enabled and a C++20 compiler named c++. The Python script builds its helper in a temporary directory. No third-party package or network access is needed.

    python3 -I -B check.py 8 10
    python3 -I -B check.py

The first line runs two quick examples. The second replays every record and takes longer. Each record is [h, greedy prefix, competing prefix, G]. Both prefixes include 0. The script verifies the prefixes independently for validity, then compares exact fractions, then checks the coverage claims. Only the final verified message certifies the full run.

The optional regression script runs 36 small comparisons with direct multiset enumeration. It checks that an artificially increased gap and a skipped admissible term both fail. Half of the tests keep only the base weight in bitsets, forcing the recursive path even at very small orders.

    python3 -I -B regression.py

## Why the finite checks imply a strict infinite comparison

Write a prefix as P = {0, w₁, …, w_d}, W = w_d, with w₁ = 1. Define D(P,p,q) as the set of sums ∑ zᵢ wᵢ with integer zᵢ and with total positive and negative masses at most p and q respectively, counting the negative mass positively.

1. **Extension.** Given a valid B_h prefix, adjoining x > W fails precisely when sx belongs to D(P,h,h−s) for some integer 1 ≤ s ≤ h. Subtract the common terms of the two equal h-sums. If no net x remains, validity of P would force equality of the original multisets. Otherwise move the s residual copies of x to one side. Conversely a signed equality gives two different sums by padding with zeros. Appending hW+1 is therefore always valid and every competing prefix extends to an infinite set.

2. **Separation.** The certificate proves [0,G) ⊆ D(P,h−1,h−1), with integer endpoints understood. All positive differences y−x with W ≤ x < y in any valid continuation are at least G. Otherwise a signed representation gives y plus at most h−1 old terms equal to x plus at most h−1 old terms. Padding with zeros makes a collision since y is new. In particular w_i ≥ W + (i−d)G when i>d.

3. **Packing.** Set p = ⌊h/2⌋ and q = h−p. Every signed vector for the first i positive weights with these budgets has a different value. Two equal values would give an equality of sums of at most p+q=h terms on each side after crossing the negative parts. Zero padding and uniqueness force the original vectors to agree. For j positive and k negative coordinates the support count is C(i,j) C(i−j,k). The admissible positive multiplicities on those coordinates have counts C(p,j) and C(q,k), by summing positive compositions up to each budget. Thus

       L(i,h) = ∑_{j=0}^p ∑_{k=0}^q C(i,j) C(p,j) C(i−j,k) C(q,k),

   omitting j+k>i. All values are in [−q w_i, p w_i], so w_i ≥ ⌈(L(i,h)−1)/h⌉.

4. **Tail.** For d<i<N use the larger of the two lower bounds on w_i. For i≥N = max(100,h+1,d+2), one may instead choose h distinct labels among the i+1 labels including zero, assigning exactly p of them positive signs. These C(i+1,h) C(h,p) choices have different values by the same crossing argument, using equal total budgets on each side. Even the zero label and its sign are determined by the nonzero signed coordinates and the two fixed sign counts. Consequently 1/(w_i+1) ≤ h/[C(i+1,h) C(h,p)]. Summing from N to infinity gives

       h² / [(h−1) C(h,p) C(N,h−1)],

   because 1/C(i+1,h) equals h/(h−1) times the difference of 1/C(i,h−1) and 1/C(i+1,h−1).

The program subtracts the greedy prefix mass and both parts of its tail bound from the competing prefix mass. Positivity suffices for the claim since adding further terms only increases the latter. Each mass is ∑ 1/(a+1), including a=0. Individual comparisons do not establish the same verdict at other exponents or at untested orders.

## Coverage details

Python checks extension at every included term of both prefixes. At a signed-sum target t, the coefficient z of the largest term w must satisfy −q≤z≤p and −q u≤t−zw≤p u, with u the next smaller weight. Recursion over that range uses budgets p−max(z,0), q−max(−z,0). At weight 1 all integers in [−q,p] occur.

C++ verifies that every omitted greedy choice x∈(W,T) fails extension when T is the next claimed term. It also proves the final separation interval. The lower weights are stored as exact bitsets. If P' = P ∪ {w}, the union of D(P,p,q), w+D(P',p−1,q) and −w+D(P',p,q−1) gives D(P',p,q), omitting a summand when a budget would be negative. Shifting the origin by qw gives the respective bit shifts q(w−W), w and 0.

For larger weights recursive search uses the same count decomposition. For a target block [a,b] the necessary overlap conditions at count z are

    a − p u ≤ z w − max(z,0)u,
    b + q u ≥ z w + max(−z,0)u.

Both right sides are increasing functions of z. Their slopes are w and w−u on the two half-lines, so integer floor and ceiling division give safe pruning bounds. The code assembles successful bits by unions. Cached central intervals come directly from bitsets or by adjoining translated central intervals only where they touch the previous interval. These are sufficient conditions for coverage.

For efficiency, group x = y + jW with 0≤y<W and 0≤j≤J=⌊(T−1−y)/W⌋. For k=0 or 1, representing y−kW with the earlier weights and budgets p−max(k+J,0), q−max(−k,0) suffices for every such j. Indeed, the signed coefficient at W becomes k+j. A block may overestimate J harmlessly by using its smallest y. For any remaining positions the code checks each row separately. In the greedy check it also tests s≥2 for individual misses. The gap check uses no multiples.

The C++ input bounds allow h≤200 and all prefix terms ≤10¹⁴. Signed 64-bit arithmetic suffices for the count products, target blocks and interval endpoints. All reciprocal arithmetic uses Python integers and fractions.
