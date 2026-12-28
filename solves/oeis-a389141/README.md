# The least universal multiplier for decimal halving is 68

For every positive integer $n$, the smallest terminal value obtainable from **any** positive multiple of $n$ is

$$
G(n)=
\begin{cases}
1 & 5\nmid n,\\
5 & 5\mid n,\ 25\nmid n,\\
15 & 25\mid n.
\end{cases}
$$

The same multiplier $68$ attains $G(n)$ for every $n$. No smaller fixed multiplier works. This differs from the least multiplier $a(n)$ chosen separately for each input.

## Questions and answers

Ali Sada’s [A389140](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A389/A389140.seq) and [A389141](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A389/A389141.seq) date from 24 September 2025. Choose any consecutive block of decimal digits representing an even positive integer with no leading zero. Replace it by the usual decimal representation of its half. Continue to a terminal value and minimize over all choices. A389140 is the minimum for a given starting value. A389141 asks for the first positive multiplier that gives the best possible minimum.

We prove the three strict thresholds proposed by Pontus von Brömssen on 27 September 2025. Residues in the table are decimal.

| Condition | Conclusion |
|---|---|
| $n>8060$ and either $n\bmod100\in\{25,50\}$ or $n$ is even with $n\bmod20\ne10$ | $a(n)=1$ |
| $n>4030$ and either $n$ is odd with last digit other than 5 or $n\bmod100\in\{10,30,70,75,90\}$ | $a(n)=2$ |
| $n>2015$ and $n\bmod10=5$ but $25\nmid n$ | $a(n)=4$ |

Also $a(4000)=3$, and every later term belongs to $\{1,2,4\}$.

## Proof

**Obstructions.** Every genuine move decreases a positive number. Divisibility by five persists. An odd last digit cannot change, and a nonempty prefix before it cannot disappear. In particular, the ending 75 is permanent. For a path to 5, the initial number must be 5, 10 or a number ending in 20, 40, 60 or 80. This is a backward invariant. A move leaving at least two digits untouched preserves the ending. With one untouched zero or none, reversing the replacement doubles the relevant last digits. A move to 5 must come from 10, and one to 10 from 20. This proves the lower bound for multiples of 25 as well, since 10 itself reaches 5. All three proposed minima are terminal.

**The exceptional set.** For every even input coprime to five, the minimum is one except at

```text
6 12 14 18 22 24 28 36 42 44 48 56
66 72 74 78 82 84 88 96 106 206 406 806
```

At these 24 values it is three. For inputs below 1614 the kernel checks a descending move to one or back into the nonexceptional class. It separately checks paths down to three within the exceptional list and a 42-element set closed under all choices, with least element three. For $n\ge1614$ use the following descent.

1. If $4\mid n$, halve the entire input.
2. Otherwise, if the prefix before the last digit is even, halve that prefix.
3. In the remaining case the last digit is 4 or 8. Halve it alone.

Each result is smaller, still even and coprime to five, and greater than 806. This proves the assertion by strong induction.

**Other endings.** A path $x\to1$ can be replayed with a zero appended, then $10\to5$. Appending a 5 instead gives $10x+5\to15$. It follows that $100q+25$ reaches 15 if $q$ is outside $\{1,2,4,7,8\}$, by applying the list to $10q+2$. The same holds for $100q+50$ by halving the last two digits.

For $q>0$, $100q$ reaches 15 whenever $q$ is outside $\{3,5,6,9,10,20,40,80\}$. Halve the whole input. Even $q$ reduces to a smaller hundred and odd $q$ gives an ending 50. The five cases where that argument might enter the excluded lists have alternative first steps

$$
1200\to1100,\quad 1800\to1400,\quad 16000\to13000,\quad
1500\to1250,\quad 1700\to1350.
$$

**Sharp universal constant.** No exceptional input above is divisible by 34. If $5\nmid n$, use $68n=34(2n)$. If $n=5t$ with $5\nmid t$, use $68n=10(34t)$ and append a zero. For $n=25t$, use $68n=100(17t)$ and the hundreds lemma. Conversely, a universal $k$ must send $15k$ to 5, so $4\mid k$ and $5\nmid k$. For each remaining $k<68$, one of $k,3k,15k$ is trapped away from its required minimum. The two finite invariants and the exhaustion of these $k$ are checked in `least_universal`.

**Individual least multipliers.** The constructions above attain the three rows of the table. The ending obstructions exclude all smaller multipliers for each row. A closed 14-element set containing 4000 and 8000 excludes 15, while 12000 reaches 15. Beyond 4000 the multiplier four always works. If three works then two also works. For the latter implication the only extra case below the uniform cutoffs that needs a separate check for target five is $8040=10\cdot804$.

## Evidence and scope

[Lean](A389141.lean) implements a block using its length and the number of untouched trailing digits. `cut` checks the leading digit and parity before choosing the new place value. `move` restores all trailing digits, including zero padding. An invalid choice leaves the input unchanged, which has no effect on reachability or terminality. For each finite invariant, `move_small` proves all larger cut positions idle.

- `Halving.even_minimum` proves the full even nonmultiple-of-five claim of A389140.
- `minimum`, `least_universal` and `exists_first` prove the global minimum, sharp universal multiplier and existence of a least multiplier for each input. `first_iff` connects the latter definition to minimization over terminal values.
- `first_one`, `first_two`, `first_four`, `at_4000` and `after_4000` prove the five individual claims above.

Run in this directory with the pinned toolchain and dependencies.

```sh
lake exe cache get
sh reproduce.sh
python3 check_halving.py
```

The shell script checks the listed declarations and replays the module through `leanchecker`. The finite certificates use kernel reduction. [The separate Python program](check_halving.py) tries decimal substrings as strings and computes minima bottom up through 680,000. To repeat the data comparison, save [Michael S. Branicky’s table](https://oeis.org/A389140/b389140.txt) and [von Brömssen’s table](https://oeis.org/A389141/b389141.txt) locally and run `python3 check_halving.py b389140.txt b389141.txt`. Both matched at all 10,000 published inputs.

## Prior work

The [halving entry](https://oeis.org/A389140) credits Branicky and David A. Corneth with the concatenation observation, von Brömssen with the lower bounds, and Branicky with earlier substring enumeration. [John Aziz’s Project C proof](https://github.com/johnaziz23/project-c/commit/ce3c187b059cca2c60ef90fb570b00cc472c2b97) with GPT-6.3 Astra already establishes the existence of a suitable multiplier for inputs coprime to five. We claim no priority for that assertion. The present proof classifies the exceptional even inputs, covers the remaining multiples, determines the sharp universal constant and proves the conjectured least-multiplier behavior.

Searches on 28 December 2026 by both identifiers, the halving rule, the cutoffs and the authors found no earlier resolution of those stronger claims. Historical priority and external review remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof, formalization and checks.

Submitted via the sunidhiashtekar account in [PR #208](https://github.com/sarveshkapre/discoveries/pull/208).
