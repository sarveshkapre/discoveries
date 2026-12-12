# Sharp ternary-block discrepancy for A397244 modulo three

Follow-up to PR #29, pinned at 01174535963e1bf14b4856a2e54e88e17f08a9da. The earlier branch already contains the prefix-count recurrences and coefficient-to-automaton bridge. The new mathematical result is the exact maximum of signed discrepancy over all aligned ternary blocks, and uniform bounds for arbitrary intervals. No claim of publication priority. The Lean extension is a draft until the dedicated workflow completes; the analytic deductions are written mathematics, not Lean theorems.

## Theorem

Let c(n) be A397244 modulo three, I(h,k)=[h*3^k,(h+1)*3^k), S(I) the number of nonzero residues and D(I) the number of ones minus twos. Set N(k)=S(I(0,k)). Then for k>=0,

    max_{h>=0} S(I(h,k)) = N(k)

and

    max_{h>=0} |D(I(h,k))| = B(k)
    B(0)=1
    B(k)=1+2^(k-1)                  for odd k
    B(k)=2^(k-1)+2^(k/2-1)          for positive even k.

Equality for signed discrepancy is attained with positive sign at h=0 when k is odd, and h=8 when k is positive even.

## Proof

Use the states 0,...,9 and the transition table in verify_a397244.py. The order is c,g,one,zero,a,b,plus,r,negA,negR in HannaMod3.lean. The original coefficient bridge hanna_residue_by_digits identifies coefficients with least-significant-digit-first words. Leading high zeros do not change the terminal output.

Let v_k be the row of counts after consuming k low digits from state 0; for k>=1, v_k[0]=0 and v_k[1]=v_k[2]=1. Write p_k=v_k[4]-v_k[8], q_k=v_k[5]-v_k[6], r_k=v_k[7]-v_k[9]. These are initially all zero at k=1. Direct table multiplication yields

    p'=1+p-q+r
    q'=1-p+r
    r'=p+q+r

and the two-step map (1+3p+r, 2q, 2+p+3r). Since the k=2 triple is (1,1,0), all three differences are nonnegative. Also p_k+r_k=2^(k-1)-1 by the one-step sum recurrence, and q_k=0 for odd k, q_k=2^(k/2-1) for even k by the two-step q recurrence.

Let w_h(i) be the terminal signed output from state i after reading h. It lies in {-1,0,1}. Each transition respects the sign-reversing pairs (4,8), (5,6), (7,9), with the zero state 3 fixed. State 2 has signed output 1 for h=0 and 0 otherwise. Thus

    D(I(h,k)) = w_h(1)+w_h(2)+p_k*w_h(4)+q_k*w_h(5)+r_k*w_h(7).

At h=0, this is 2+p_k-q_k+r_k. At h>0, its absolute value is at most 1+p_k+q_k+r_k. When k is odd the h=0 value exceeds the latter bound. When k is even q_k>=1, so the latter bound dominates the absolute h=0 value. At h=8, whose ternary digits are 22, w_h(1)=w_h(4)=w_h(5)=w_h(7)=1 and w_h(2)=0. This attains the even-k bound. Substitute p_k+r_k and q_k. The singleton case is immediate. For the nonzero count, the absorbing zero state cannot be revived by a high prefix, whereas every other state already has nonzero terminal output at h=0. This proves the first maximum.

## Consequences

The known recurrence N(k+2)=2N(k+1)+2N(k)-3 (k>=1), N(0)=1,N(1)=2,N(2)=4 yields

    N(k) = 1 + (1/2+1/sqrt(3))*(1+sqrt(3))^(k-1)
             + (1/2-1/sqrt(3))*(1-sqrt(3))^(k-1), k>=1.

Put alpha=log_3(1+sqrt(3)), beta=log_3(2). Every finite interval of L>=1 consecutive integers partitions into maximal aligned ternary blocks, with at most four at each scale. Indeed the parents of maximal blocks must cross a boundary cut, and there are at most two such parents per scale, each with at most two included children. Summing the geometric bounds proves uniformly in the starting index

    S(I)=O(L^alpha), |D(I)|=O(L^beta).

Both exponents are sharp by the first blocks of length 3^k. On prefixes [0,X), monotonicity between consecutive powers of three gives S=Theta(X^alpha), so the proportion of ones among nonzero residues is 1/2+O(X^(beta-alpha)). The support has upper Banach density zero. Conditional balance in *every* interval is not asserted.

A further fluctuation: for k>=1 let U_k=v_k[4]+v_k[8]+v_k[7]+v_k[9] and V_k=v_k[5]+v_k[6]. Table multiplication gives U_(k+1)=1+2U_k+2V_k, V_(k+1)=1+U_k, N(k)=2+U_k+V_k. Thus N(k+1)=2N(k)+U_k. The block h=1 has S=1+U_k. Therefore F(2*3^k)=1+N(k+1)-N(k) for F(X)=S([0,X)), and F(2*3^k)/F(3^k) tends to sqrt(3), not 2^alpha. In fact alpha>4/5 since (1+sqrt(3))^5>3^4, and 2^(4/5)>sqrt(3) since 2^8>3^5. This rules out F(X)~C*X^alpha for any constant C.

## Replay

    python3 verify_intervals.py  # requires numpy
    lake build
    lake env lean HannaMod3Intervals.lean

The Python program independently derives the residues from Hanna's defining diagonal through n=400 and from reciprocal convolution through n=59048, verifies the automaton outputs and all 88,573 aligned blocks therein, enumerates all 23 possible signed terminal-weight vectors, and checks the extremal formulas with exact integers for k=0..200. These checks support but do not replace the universal mathematical proof. The Lean file imports HannaMod3, states the sharp finite bound, parity formulas, attainment and shifted coefficient connection, and prints axiom dependencies. Until successful elaboration is observed, do not call it Lean-verified.

Related established methods: Rowland–Yassawi (https://arxiv.org/abs/1310.8635) and Heuberger–Krenn (https://doi.org/10.1007/s00453-019-00631-3). The result here is specific to Hanna's sequence; no new general automaton method is claimed.
