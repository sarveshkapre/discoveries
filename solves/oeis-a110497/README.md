# The extra initial one in the maximum-denominator sequence

Leroy Quet and Robert G. Wilson v defined two sequences in 2005.
Start each with 1. Permute **all** previous terms into a finite continued
fraction $[b_1;b_2,\ldots,b_r]$. Append the largest reduced numerator for
[A105787](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A105/A105787.seq) or the largest reduced denominator
for [A110497](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A110/A110497.seq). Call the sequences $N$ and
$D$ respectively, with first index 1.

Georg Fischer's observation of 2 November 2018 holds for every $n\ge2$,

$$D(n)=N(n-1).$$

For example, $N(5)=28$ comes from $[2;1,1,5]=28/11$.
The denominator history at its next step has an extra 1. Putting that 1
first gives $[1;2,1,1,5]=39/28$ and witnesses $D(6)=28$.

## Which permutations maximize the denominator?

For a list $L$ of positive integers write $(P(L),Q(L))$ for its numerator
and denominator. Use the empty-tail convention $(1,0)$. Prepending $x$ gives

$$P(xL)=xP(L)+Q(L),\qquad Q(xL)=P(L).$$

These coordinates stay coprime. Increasing one entry strictly increases
$P$ and weakly increases $Q$. At the modified position this follows from
positivity of the tail numerator. Each earlier positive coefficient then
preserves the two inequalities by the displayed rule.

Let $a$ be a minimum entry of a nonempty list. A permutation maximizes
the denominator **if and only if** it starts with $a$ and the remaining
list maximizes the numerator among permutations of the other entries.

Indeed, if it starts with $b>a$, exchange $b$ with an occurrence of $a$.
This increases one coefficient in the tail, strictly increasing its
numerator and hence the full denominator. Once a minimum is first, the
optimization over the tail is exactly the numerator problem. The argument
also covers a singleton and repeated copies of the minimum.

## Applying the rule to the growing lists

The first $i+1$ terms of $D$ are a 1 followed by the first $i$ terms of $N$.
This holds at $i=0$. In that history the extra 1 is a minimum since every
numerator is positive. By the preceding argument the next denominator is
the largest numerator from the remaining history, including the empty case
where $P([])=1$. This proves the assertion by induction.

## Verification and scope

From this directory, with elan and Python 3.9 or newer, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_maxima.py
```

In [Lean](A110497.lean), `ContinuedMax.scores` identifies both continuants
with the reduced rational scores, `maximizer` proves the two-way criterion
and `history_shift` and `formula` cover the recursive sequences. The code
uses index $i$ for OEIS index $i+1$.

The Python check builds the two sequences independently. For each multiset
it retains undominated numerator-denominator pairs. A discarded pair cannot
improve a maximum after any shared prefix because the update is monotone
in both coordinates. The check also tries each permutation with exact
rational arithmetic through seven entries. It matches all 11 published
numerator terms and all 12 denominator terms by digest.

Extremal arrangements of a fixed continuant have a substantial literature,
including [Ramharter's results surveyed here](https://arxiv.org/abs/2105.00496).
Here the first entry is the integer part, so maximizing the denominator
requires deciding which occurrence to omit from the tail. The contribution
is the proof of Fischer's shift for the two independently generated histories.
Searches for the identifiers, authors and permutation problem on
28 December 2026 located no earlier proof of that shift. Independent review
is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the argument,
Lean proof, independent check and exposition.

The original [pull request #202](https://github.com/sarveshkapre/discoveries/pull/202) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
