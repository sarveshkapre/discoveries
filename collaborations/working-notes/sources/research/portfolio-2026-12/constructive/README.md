# Computing the Class 110 correspondence

This addendum accompanies the Class 110 enumeration. It leaves the approved preprint and the submitted Lean snapshot unchanged. The executable algorithm and its complexity analysis are new work for review. They are not included in the kernel proof.

## What the correspondence does

Order both classes lexicographically. Find the zero-based rank of a word in its own class, then select the word with the same rank in the other class. For example, rank 11 at length five sends **00021** to **00022**. At length zero the empty word maps to itself.

Matching equal ranks is elementary. The useful issue is whether one can compute the rank **without enumerating the classes**. At length 48 the class size is 1,625,701,140,345,170,250,548,615,520. The following procedure stores just a triangular table of coefficients and one current prefix during each walk.

## Counting the children of a prefix

Use the notation of the approved manuscript. Precompute $[z^j]A_g,B_g,C_g,D_g,P_g,Q_g,R_g$ in increasing degree for $g+j\le n+1$ and $g\ge1$. The degree-zero entries are one except for $B,D$, which start at zero. In each recurrence below, a product of two series means ordinary convolution.

For the first four series use the manuscript’s coefficient recurrences. Every dependency from degree $j>0$ has smaller degree and width at most $g+1$, so all requested entries are present. The right-hand tables obey
\[
 P_g=1+z\sum_{h=2}^{g+1}P_h,\qquad
 Q_g=1+zP_g+z\sum_{h=2}^{g+1}Q_h,\qquad
 R_g=1+zR_{g+1}+z\sum_{h=2}^{g+1}Q_h.
\]
These are exactly the three kinds of moves from positive prefixes with no late zero available, positive prefixes with one available, and all-zero prefixes. In particular $Q_g$ is evaluated by moving to $P_g$ when the late zero is chosen.

For a left-hand prefix, scan its gaps from left to right. Let $F=f(\alpha)$ represent the preceding gaps, initially 1. Suppose the current gap has width $g$. Let $\delta=1$ if this is the last gap and the state is growing, and zero otherwise. Write $w=g+\delta$. Use $(L,H)=(C,D)$ if $\delta=1$ and $(L,H)=(A,B)$ otherwise.

* Choosing the already-seen value discards the previous gaps. Its continuation series is $L_w+H_w$.
* For an unseen value at offset $1\le d<g$, the continuation series is $L_{w-d}(A_d F+B_d)+H_{w-d}$.
* To skip this entire gap and consider the next, replace $F$ by $A_g F+B_g$.

Each expression follows directly by applying the affine identities in the enumeration proof to the child’s gap list. Extract the coefficient of the number of positions remaining after the move. The right-hand child weights use $P,Q,R$ directly. For each prefix of length $i$ the total width is at most $i+1$. After an extension the largest required width is $i+2$ and there are $n-i-1$ moves left. This explains the triangular cutoff.

## Correctness and cost

Distinct legal labels index disjoint consecutive blocks of words in lexicographic order. Completeness of the extension rules implies these blocks exhaust the class below the current prefix. To rank, add the weights of the preceding blocks at every step. To unrank, subtract whole block sizes until the residual rank lies in the current block. These operations are inverse by induction on remaining length. The equality of total counts makes the composition a bijection, with the reversed composition its inverse. It need not preserve prefixes. Even at length three, the two trees have different multisets of numbers of children.

For ordinary schoolbook convolution, each of $O(n^2)$ table cells takes at most $O(n)$ splits and $O(n)$ operations per split. During a walk, each of $O(n)$ positions has at most $O(n)$ candidate labels. Computing a truncated prefix or child series costs $O(n^2)$ integer operations. Total preprocessing plus one conversion therefore takes $O(n^4)$ arithmetic operations and $O(n^2)$ stored integers. This is an arithmetic count, not a claim of constant-time operations on arbitrarily large integers. Enumerating all test words in the separate regression suite has a higher cost.

## Evidence and limits

Run `python3 bijection.py`. The test independently recognizes forbidden triples by relative order and equality. It compares full sorted lists, both ranks and both directions for all 4,708 matched pairs at lengths zero through eight. It also checks 20 ranks at each of lengths 12, 24 and 48. These are regression tests.

The [Lean theorem](https://github.com/sunidhiashtekar/discoveries/blob/d6446316f6448b140ea01d1e85bc849346aa19fc/Class110Solution.lean#L12) derives existence from equal finite cardinalities. It does not identify the particular bijection with the rank map. The lifting of the coefficient recurrences into a verified executable implementation is a separate project. No priority claim is made for lexicographic ranking as a technique.
