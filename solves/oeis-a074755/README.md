# Ten to thirteen trimorphic numbers at every width

For a decimal integer $x$ of exactly $n$ digits, its cube ends in $x$ precisely when $x^3\equiv x\pmod{10^n}$. David W. Wilson’s [A074755](https://oeis.org/A074755) (September 28, 2002) gives bounds of 8 and 13 for $n\ge3$ and conjectures that the lower bound can be raised to 10. See the [dated source](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A074/A074755.seq).

**For every $n\ge3$, there are between 10 and 13 such integers, inclusive.** The upper endpoint occurs at $n=3$ and the lower one at $n=13$.

## Start with the 15 possible endings

Put $p=2^{n-1}$, $q=5^n$ and $M=pq=10^n/2$. Robert Israel (July 7, 2014) gives the complete residue description in A074755. Here is its derivation.

* Modulo $q$, one of $x-1,x,x+1$ must absorb the full power of five, so $x$ is $0,1$ or $-1$.
* Modulo $2p$, an even $x$ must be zero. When $x$ is odd, one of $x-1,x+1$ is twice an odd number, so the other must be divisible by $p$. Conversely either divisibility suffices. This gives the five residues $0,1,-1,p+1,p-1$.

The Chinese remainder theorem gives 15 solutions in $[0,2M)$. The representatives 0 and 1 are too short, proving the upper bound.

## Reflect the short representatives

Reduce the short representatives modulo **$M$**. The five choices on the even side now collapse to $0,1,-1$ modulo $p$. Together with the three choices modulo $q$ this leaves just nine possible positions in $[0,M)$. This set is closed under negation.

All short representatives lie in $[0,10^{n-1})=[0,M/5)$, so reduction is injective on them. Each **positive** short representative $x$ uses up two of the nine positions, $x$ itself and its reflection $M-x$. These positions cannot overlap across representatives, since all the reflections lie above $4M/5$. The position 0 uses one more. Thus at most $1+(9-1)/2=5$ representatives are short. At least $15-5=10$ have the required width.

At width 13 the five short representatives are 0, 1, 81787109375, 81787109376 and 163574218751. At width 3 the thirteen qualifying numbers are listed explicitly in `Trimorphic.sharp`.

## Verification

[The Lean proof](A074755.lean) checks the residue calculation and its cardinality in `Trimorphic.fifteen`, the bounds for the exact decimal interval in `Trimorphic.bounds` and both sharpness witnesses in `Trimorphic.sharp`. The endpoint checks use 18 individual cubes. No search over thirteen-digit integers is needed.

From this directory with the pinned toolchain and Mathlib revision, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_widths.py
```

The replay prints the standard axiom dependencies and runs `leanchecker`. The independent Python implementation prepends each possible digit to the previous width’s roots and checks the cube directly. Supplying the downloaded [Eric M. Schmidt table](https://oeis.org/A074755/b074755.txt) as its only argument reproduced all 1,000 counts.

## Prior work and roles

Wilson gave the original interval. Israel supplied the residue classes and code. Eric M. Schmidt’s [A033819 comment](https://oeis.org/A033819) (April 8, 2013) identifies the constituent sequences. The additional step here is the reflected-pair bound on short representatives. Searches through December 28, 2026 by both identifiers, names and the equivalent decimal count across the web, GitHub and DOI metadata located no earlier proof of the lower bound of ten. Historical priority remains open to correction.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the reflection proof, formalized the complete argument, ran the checks and wrote the exposition. Independent mathematical review is pending.

The original [pull request #184](https://github.com/sarveshkapre/discoveries/pull/184) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
