# Arbitrarily long runs of twos in A281579

Rémy Sigrist’s [fourth conjecture](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A281/A281579.seq) asks whether infinitely many runs of consecutive twos occur. **For every $M$ there is a maximal block of twos starting at index at least $M$ and containing at least $M$ terms.** Both neighboring terms, when present, differ from two.

The [fifth conjecture](https://oeis.org/A281579) about unbounded values was already proved in the equivalent [A380317](https://oeis.org/A380317) convention. We use that result to obtain long increasing stretches. The extra step is to feed those stretches back into the rule for first differences and descend on the starting value.

## Setup and previous results

Index from zero here. Write $a_i$ for A281579 minus one. An arithmetic progression of $a_i+1$ terms has $a_i$ differences. Successive progressions share their endpoint. Subtracting one preserves all differences and lexicographic order, so $a$ is the first positive sequence listing the lengths of its constant first-difference runs.

Put $b_j=\sum_{i<j}a_i$. The state before run $j$ is $(h,v)$, where $h=a_{b_j}-1$ and $v$ is the preceding slope. Given input $k=a_j$, the least feasible slope is $-\lfloor h/k\rfloor$, raised by one if that would repeat $v$. For the first run the slope is zero. The new height is $h$ plus $k$ times the chosen slope.

We use the earlier proof that this greedy process constructs the required sequence, rises by at most one per step, and is unbounded. It follows that slope-one runs have unbounded lengths. In fact a slope-one run of length $k$ starts at a value at most $k$, so it ends at a value at most $2k$. A first crossing of arbitrarily large levels must take place during one of these runs.

## What happens on ascending inputs

Call the state **ready at $k$** when $h<k$ and $v=0$. It will take slope one.

1. On successive inputs $p,p+1,\ldots$, a ready state occurs at input $p+t$ for some $1\le t\le4$. After the first step the height is below $2p$. At input $k=p+1$, a height below $k$ is ready or becomes ready after a flat step. A height from $k$ to $2k-1$ permits a down step unless the previous slope was $-1$. In that case a flat step comes first, after which the height is low or the down step is available. After a down step one flat step suffices.
2. From a ready state of **positive** height $h$, the three inputs $k,k+1,k+2$ take slopes $+1,-1,0$. The heights become $h+k,h-1,h-1$. We are ready again, one unit lower.

## Descent

Fix $M$. Suppose every run whose length is at least $M+2$ starts at positive height. Set

$$C=M+6,\qquad L=4+3C.$$

Choose an ascending stretch $a_{q+i}=p+i$ for $0\le i\le L$ with **smallest** possible $p\ge M+2$. Such stretches exist by taking part of a sufficiently long slope-one run.

The two observations apply to these inputs. At $p+t$ the ready height $h$ satisfies $h<p+t$. After $C$ cycles we are ready at $j=q+t+3C$, with height $h'=h-C$. All inputs used are at least $M+2$, so the assumed positivity makes every cycle legal. We have $t+3C\le L$.

Run $j$ therefore outputs a new ascending stretch of length $a_j=p+t+3C$ in differences, starting at value $h'+1$. Since $p+t>h\ge C$, this length is at least $L+M+1$. Discard its first $M+1$ steps. The remaining stretch has at least $L$ steps and starts at

$$p'=h'+M+2=h-C+M+2<p+t-4\le p.$$

But $p'\ge M+2$. This contradicts minimality. Hence arbitrarily long difference runs start at height zero.

At height zero, the new slope is zero unless the preceding slope was zero. In the latter case the preceding run is flat at the same height, and its length is at least $a_j-1$ by the rise bound. Either way we get a maximal constant block of ones in $a$, hence twos in A281579. Its start goes arbitrarily far out since $a_i\le i+1$ and $b_i\ge i$. Maximality comes from the two slope changes.

## Reproduction

```sh
lake exe cache get
sh reproduce.sh
python3 check_twos.py
```

[The new Lean file](A281579.lean) proves the descent (`Twos.large_zero`), transfers the lexicographic rule (`sigrist_earliest`), and proves `long_twos` and `repeated_twos`. The replay compiles and kernel-checks **both** modules and prints the axiom sets. The [independent check](check_twos.py) generates over a million terms in Sigrist’s convention and re-parses all the difference runs. For the two table checks pass [Sigrist’s table](https://oeis.org/A281579/b281579.txt) and [McCarty’s table](https://oeis.org/A380317/b380317.txt) as local filenames, in that order.

## Attribution and scope

Sigrist posed the questions in 2017. Dominic McCarty found the shift to A380317, recorded by N. J. A. Sloane in 2025. [The dependency](RunLengths.lean) combines the [definitions](https://github.com/lefttosolve2/open-math-agents/blob/2b4ff13d81b8e611fa40561ed619330a64873491/statements/oeis-a380317.lean) by MasonEAX1337 and [prior proof](https://github.com/lefttosolve2/open-math-agents/blob/2b4ff13d81b8e611fa40561ed619330a64873491/proofs/oeis-a380317.lean) through `no_bound`. The latter is credited to [bufoproover](https://github.com/lefttosolve2/open-math-agents/pull/201393) in [deetilya’s accepted version](https://github.com/lefttosolve2/open-math-agents/pull/250808). See also [amp2600’s earlier submission](https://github.com/lefttosolve2/open-math-agents/pull/171243) and [the review](https://github.com/lefttosolve2/open-math-agents/issues/321581). The dependency retains the [Apache license](LICENSE), [notice](NOTICE) and change description. Its `up_cycle` also uses the three-step pattern in a different argument.

The claim here is recurrence with unbounded block lengths. Searches on 28 December 2026 by both sequence numbers, A281900, the exact question, and related proofs found no earlier solution to conjecture 4. Independent review and historical priority remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the new descent, formalization and checks.
