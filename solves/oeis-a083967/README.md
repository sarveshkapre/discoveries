# One in ten decimal numbers admits a balanced cut

Jon Perry's [A083967](https://oeis.org/A083967) (June 19, 2003) lists integers whose digits admit a cut into consecutive nonempty blocks of equal sum. On September 10, 2025, Stefano Spezia proposed that the number of $n$-digit terms is the $(n-1)$-st term of [A052268](https://oeis.org/A052268) for $n\ge 2$. See the [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A083/A083967.seq).

**The count is $9\cdot10^{n-2}$.** In any base $b\ge2$ the answer is $(b-1)b^{n-2}$. The first digit must be nonzero. The second block may start with zeros. The blocks may have different lengths and digits stay in their original order. These conventions agree with the examples and the programs by Spezia, Michael S. Branicky and Michel Marcus.

## Encoding the cut

Keep the left block. In the right block replace each nonzero $d$ by $b-d$, leaving zeros alone. Each nonzero right digit and its replacement now contribute $b$ together. Since the original left sum equals the original right sum, the encoded word has digit sum **$bk$**, where $k$ counts the nonzero right digits.

A word can admit several cuts. The intervening digits have sum zero, so the transformation leaves them unchanged. For instance the three cuts of 1001 all encode as 1009.

Conversely, take any $n$-digit word whose sum is $bk$. If it has $j$ nonzero digits then $0<bk<bj$. Reflect the last $k$ nonzero digits. The left sum is $bk$ minus the old right sum, exactly the new right sum. Both blocks are nonempty because $0<k<j$. This recovers the original word uniquely, including when there are zeros beside the cut.

Thus the desired words correspond bijectively to words with digit sum divisible by $b$. Each admissible prefix of length $n-1$ has precisely one final digit bringing the sum to zero modulo $b$. There are $b-1$ choices at the start and $b$ for each of the other $n-2$ free digits.

## Verification

[The Lean proof](A083967.lean) represents integers by their unique most-significant-first base-$b$ expansions. `Tickets` uses an existential cut, so the count is of words, with no distinguished cut. `BalancedDigits.general` constructs the two equivalences above and counts words of length `n + 2`. `BalancedDigits.decimal` sets the base to ten. No enumeration is used in the proof.

From this directory, with the pinned Lean and Mathlib versions, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_cuts.py
```

The replay prints dependencies on `propext`, `Classical.choice` and `Quot.sound` and runs `leanchecker`. The separate Python check tries every cut at lengths 2 through 6 in bases 2 through 10. It also matched all 1,001 terms of [Grant Garcia's table](https://oeis.org/A083967/b083967.txt) when run with the downloaded table path as the sole argument.

## Scope and credit

Equal-length lucky tickets impose a fixed midpoint. [A387866](https://oeis.org/A387866) asks about products, and [A387911](https://oeis.org/A387911) uses digital roots. The source gives a conjecture, examples and tests. Searches through December 28, 2026 by identifier, author and equivalent cut descriptions in web results, code, repositories, commits and DOI metadata located no prior proof of this count. Historical priority remains open to correction.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex devised the bijection, formalized it in Lean, ran the checks and wrote this exposition. Independent mathematical review is pending.

The original [pull request #182](https://github.com/sarveshkapre/discoveries/pull/182) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
