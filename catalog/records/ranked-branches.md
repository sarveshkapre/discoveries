# Matching uniform attachment trees by branch size

Probability and combinatorics · 2026-12-27 · Research result

**Question.** Two trees grow independently. Each new vertex attaches to a uniformly chosen older vertex. Can we find a tree on at least n^0.9 vertices in both, with high probability?

**Result.** Yes, even with the roots matched. Sorting by branch size gives n^0.92 vertices with high probability. Looking one generation further and allowing three exchanges at each step gives n^0.93.

**Verification.** Lean checks the existence of a rooted match of size at least n^0.92 with high probability. The observable algorithms, optimal exponents and tail bounds have written proofs with separate numerical checks. The question is due to Bäumler and coauthors. Ranked.uniform_tree_lower counts ordered pairs of parent arrays whose largest common rooted subtree is too small. The Lean proof uses limiting ranks. The finite algorithm sorts by observed size. The paper separates the two arguments.

The best exponent for decisions made one generation at a time is between 0.92782888 and 0.92782889. Doubling the number of generations strictly improves the exponent. The unrestricted exponent lies strictly between 0.93 and 0.99. The lower estimate still loses logarithmic factors. Existence of an exponent and an upper gap below one are prior results. See Section 1.3 for sources and scope.

**No earlier match for this finding.** Bäumler and coauthors proved n^0.83 and asked about n^0.9. Birth-order matching and upper bounds address different estimates. The Lean result covers the exponent 0.92. The improvement to 0.93 uses the paper’s exchange argument. [Literature review](<../../PRIORITY.md#ranked-branches>) · [Original question](<https://arxiv.org/pdf/2609.30098v1#page=7>) · [Earlier upper bound](<https://github.com/lefttosolve2/open-math-agents/pull/122274>) · [Lean · 0.92](<https://github.com/sarveshkapre/discoveries/blob/2890b3dabd6bc7d6f24c80d546bf1a83576ad06a/solves/ranked-branches/Ranked.lean>)

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex selected the question, developed the arguments, wrote the proofs and checks, and drafted the manuscript.

**In this archive.** [Matching uniform attachment trees by branch size](<../../solves/ranked-branches/>)

## Sources

- [Bäumler et al. · page 7](<https://arxiv.org/pdf/2609.30098v1#page=7>)
- [Paper and proof files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/ranked-branches/>)
- [Paper and references](<https://sarveshkapre.com/papers/ranked-branches/>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.uniform-attachment-tree-matching>)
- [Janson · split tree representation](<https://arxiv.org/abs/1706.05487v1>)
- [Previous upper bound](<https://github.com/lefttosolve2/open-math-agents/pull/122274>)
- [Earlier growth exponent](<https://github.com/sarveshkapre/discoveries/tree/1e94e2fb1e60f592da57f8d10e9dfc1925284c81/solves/preferential-subtrees>)
