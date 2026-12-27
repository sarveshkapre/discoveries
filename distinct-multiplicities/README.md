# A partition shift and the repeated diagonal case

Removing the ones and decreasing every larger part by one splits the constraint on the sum of distinct multiplicities into two alternatives. For a partition of n + m with statistic m, repetition of the number of ones is impossible for m > n. At equality it forces the all-twos partition.

The argument removes a possible collision in the enumeration of the right tail. The count of ones is compared to all multiplicities of larger sizes, including zero for absent parts. Only the reduction is formalized. The probability estimates in the paper use further analytic arguments.

[Paper](https://github.com/sarveshkapre/discoveries/blob/800880184b269522aee20c6f6b35a0f630450f92/solves/distinct-multiplicities/paper.pdf) · [Original proof and checks](https://github.com/sarveshkapre/discoveries/tree/800880184b269522aee20c6f6b35a0f630450f92/solves/distinct-multiplicities) · [Jovovic, OEIS A403226](https://oeis.org/A403226)

The challenge contains statement placeholders. The solution imports the proofs and prints their axiom dependencies. Run lake build in this directory with the pinned toolchain.

OpenAI Codex developed the arguments, wrote the formalizations and checks, drafted the text and prepared this module port. Sarvesh Kapre directed the research and approved the paper and proof release.
