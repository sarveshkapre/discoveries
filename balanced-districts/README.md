# The cost of winning balanced districts

Sunidhi Ashtekar and Sarvesh Kapre

[Paper](https://sarveshkapre.com/papers/balanced-districts/) · [alphaXiv](https://www.alphaxiv.org/abs/2612.winning-balanced-districts-vote-minimization) · [Hexagon](https://hexagonmath.org/2612.12006v1) · [Proof map](https://github.com/sarveshkapre/discoveries/blob/0f05bba3df499b497d28c8c06f6abcafde542f40/collaborations/three-proofs-2026/MAP.md) · [Prior work](https://github.com/sarveshkapre/discoveries/blob/0f05bba3df499b497d28c8c06f6abcafde542f40/collaborations/three-proofs-2026/PRECEDENCE.md)

## Statements

Two districts can differ in size by at most one voter. There are two parties and every voter chooses one. Count each win as $1$, each defeat as $-1$ and a tied district as $0$. A positive total wins. Let $a(n)$ be the least winning vote total over all divisions of $n$ voters into nonempty districts.

* **Minimum.** `attained` gives a winning election realizing the minimum for each $n\ge1$. The theorem `all_product_minimum` gives
  $$a(n)=\min_{u,v\ge1}\big(uv+\max(0,n+u+2v-4uv)\big).$$
  Both variables are integers. In Lean, subtraction on natural numbers truncates the parenthesized deficit at zero. The theorem `step_cost` says $a(n+1)-a(n)$ is zero or one.
* **Parity.** An odd district count always realizes the minimum by `odd_optimum`. The theorem `Fixed.count_even` identifies all electorates where an even count can tie it, including the length and distinctness of the explicit list. The theorem `maximum` gives its final element, 342. By `value_342` and `value_343`, the minimum stays at 95 when one voter is added there.
* **Size of the error.** Put $R=\sqrt{2n+1}$ and $E=4a(n)-n-1-R$. The theorem `envelope` gives $E\ge0$ for positive $n$. The theorem `upper` gives $4a(n)-n\le \sqrt{2n}+11+16n^{1/4}$ for $n\ge131072$. By `cost_limit`, $(a(n)-n/4)/\sqrt n$ tends to $\sqrt2/4$. For arbitrarily large $n$, `sixth_root` gives $E\ge n^{1/6}/6$.
* **Nearby products.** For $n\ge1$ and a real $H\le R$, `Products.transfer` shows that $E\le H$ yields positive integers $u,v$ with $|(2u-1)(4v-1)-(2n+1)|\le 2H$ and $(u-2v)^2\le 3RH$. Any pair satisfying these inequalities gives $E\le6H$. For $H<0$ both premises are impossible.

## What was known

Pontus von Brömssen supplied the election model, a numerical estimate of the limit, the list of 43 electorate sizes and the proposed endpoint. Our [PR 165](https://github.com/sarveshkapre/discoveries/pull/165) proved the limit and [PR 166](https://github.com/sarveshkapre/discoveries/pull/166) proved the endpoint. The extension gives exact membership, the odd optimum, the product minimum and estimates for the surplus. Chan’s work on almost squares motivates the comparison. Our two factors have specified congruence classes.

## Scope of the comparison

The comparison includes attainment, the product and parity theorems, the full list, consecutive electorates, the limit and explicit bounds, and a two-way comparison with restricted nearby products. The implementation of the fast search, the individual fixed-count formulas and the sharper contact classification are not separate targets here. The vote model uses integer counts with no abstentions. Conclusions about positive electorates require n ≥ 1, and the even list excludes zero. The upper bound has an explicit starting point. The comparison at scale H changes the tolerance by a factor of six in one direction. The precise order of the surplus remains open.

See [the statements](Challenge.lean), [the solution](Solution.lean) and [the exact list of targets](comparator.json). Run `lake build` from this directory, then `lake env leanchecker --fresh Solution` to replay the solution and its imports in a fresh Lean kernel. The statement file alone contains deliberate `sorry` placeholders for the compared theorems. The solution does not import it. The allowed axioms are propositional extensionality, classical choice and soundness of quotients. The local build and replay are separate from the hosted Comparator run.

## Authorship and licence

Sunidhi Ashtekar and Sarvesh Kapre are the authors of the preprint. Sarvesh Kapre directed the research and maintains this package. OpenAI Codex developed the arguments, wrote the Lean proofs and checks, drafted the paper and prepared this port. Both authors approved the preprint and reported human review covering all parts of the paper. The new module interface was checked by Codex. These checks do not establish priority or constitute independent peer review.

This project uses the [Apache 2.0 licence](../LICENSE). The linked preprint uses CC BY 4.0. The earlier proofs, sources and software dependencies retain their own licences. See [the formalization record](formalization.yaml) for exact sources and relationships.
