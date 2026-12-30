# What was known before these preprints

**Literature check, 30 December 2026 (UTC)**

We compared the statements in the papers with public work located by problem number, question, authors, hypotheses and conclusion. Searches included the OEIS and its versioned source, Mathematics Stack Exchange, arXiv, GitHub pull requests, DOI indexes and web searches for other preprints. A different notation or an unindexed result could escape the search. The comparisons below explain what we found and what we claim. They cannot establish absolute priority.

## Quet’s recurrence

[Quet’s entry A094589](https://oeis.org/A094589) gives the rule. Bill McEachen recorded an empirical estimate. [A250983](https://oeis.org/A250983) describes the increments. In the [2017 discussion](https://math.stackexchange.com/questions/2394482/asymptotics-for-the-sequence-a094589), [achille hui](https://math.stackexchange.com/a/2397146) anticipated the first two fractional powers and observed the cusps. [Our earlier proof](https://github.com/sarveshkapre/discoveries/pull/187) supplied the first correction with a uniform error bound.

The next power, of order $n^{9/8}$, already grows faster than the linear term in the 2017 approximation. We found no earlier proof of the expansion at every fixed depth, the two sharp running extremes after summing all the powers, or the change of behavior when one term is dropped at the moving cutoff. The correction uses a prefix of the sequence. See [the exact statement](MAP.md#what-complete-means-here).

## Packing and tiling

The two inequalities were known for lists of exactly five squares. See [Lan, Dósa, Han, Zhou and Benko](https://doi.org/10.1016/j.tcs.2012.07.035) and Badger’s formulas [through seven](https://arxiv.org/abs/2610.22622) and [for eight](https://arxiv.org/abs/2610.28504). Badger’s six-square obstruction illustrates why the inequalities alone cannot suffice without an extra hypothesis. [Buchwald and Scheithauer](https://doi.org/10.1111/itor.70295) prove a sharp unconditional guarantee of $5/9$ when each side is at most $1/2$. Their sharpness example is consistent with the additional three-side test in the paper. A [rectangle of suitably chosen proportions](https://doi.org/10.1016/j.proeng.2017.09.601) poses a different question from a fixed unit square.

We found no earlier criterion using the first five sides for every finite length under the area bound $14/25$. We make no claim that this bound is optimal. In the integer problem, [Gribble’s A226912](https://oeis.org/A226912) already stated the stable-row pattern. [Our original proof](https://github.com/sarveshkapre/discoveries/pull/167) established its sharp boundary. The paper also counts the first changes after that boundary. Lists of sizes are counted once, irrespective of placements.

## Two-party elections

[Reble and Sloane](https://oeis.org/A341721) require equal district sizes. [Von Brömssen](https://oeis.org/A380377) allowed sizes to differ by one, described the [fixed-count problem](https://oeis.org/A380378), and supplied the [43 values and conjectured last case](https://oeis.org/A380383). The list and numerical estimate belong to that earlier work. Our previous proofs covered the [limit](https://github.com/sarveshkapre/discoveries/pull/165) and the [last even optimum](https://github.com/sarveshkapre/discoveries/pull/166).

We found no earlier proof of the full classification for all electorate sizes together with the odd optimum theorem, exact product minimization and bounds on the excess. The comparison with [Chan’s almost squares](https://arxiv.org/abs/math/0502199) involves restricted factors, congruence conditions and a one-sided interval. The sharp order of the excess remains undetermined.

## Search record

Searches covered A094589 and its maximum rule, A226912 and the stability of integer tilings counted by size, and A380377, A380378 and A380383 with their district and tie conventions. We also searched for unequal-square packing by total area, the $5/9$ and $14/25$ constants, the 342-voter endpoint, the almost-square formulation and oscillations in self-referential recurrences. None of the five primary OEIS source files had changed since the 28 December comparison. [The proof map](MAP.md) separates the formal statements from the calculations, running-time arguments and literature judgments.
