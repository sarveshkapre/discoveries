# Rank by peeling off matching differences

On [A086918](https://oeis.org/A086918), Amarnath Murthy asks for the index of a given member. For instance, $112$ has index 4. Its difference word $01$ becomes $1$. The word for $121$ is $11$, which stays unchanged. The word for $122$ is $10$, which fails. An all-zero word passes, as the empty word is a palindrome.

The following finite recurrence computes the inclusive count $R(K)$. At a member it gives exactly the **one-based index**. It only needs the digits of $K$ and a table of smaller counts. For instance,

$$R(123454321123454321123454321123454321)=240904032208790973645.$$

## The inner count

Fix two exterior digits $a,b$. Write $B_s(n,a,b,k)$ for the number of length-$n$ fillings $w$ with decimal value at most $k$ for which the absolute differences along $awb$ form a palindrome. Interior zeros are allowed. A flag $s=1$ additionally requires a nonzero first difference. Use nonnegative bounds and omit a term whenever the indicated bound would be negative. All digit variables range from 0 through 9.

* At $n=0$ the value is $[s=0\ \text{or}\ a\ne b]$.
* At $n=1$ count the digits $x\le k$ with $|a-x|=|x-b|$, excluding $x=a$ if $s=1$.
* At $n\ge2$ write $w=xuy$. Sum over $x,y$ with $|a-x|=|y-b|$, again excluding $x=a$ if $s=1$. The contribution is

$$B_0\left(n-2,x,y,\left\lfloor\frac{k-10^{n-1}x-y}{10}\right\rfloor\right).$$

Indeed the two end differences must agree. Removing them leaves precisely the unrestricted palindrome test on $xuy$. The decimal value of $w$ is $10^{n-1}x+10\,\mathrm{value}(u)+y$, giving the new bound. The middle difference may be zero even when the first one was required to be positive.

## The initial run

Let $T(n,a,k)$ count length-$n$ tails $w$ of value at most $k$ such that the differences of $aw$ become palindromic after removing initial zeros. Then $T(0,a,k)=1$. For $n>0$,

$$T(n,a,k)=T(n-1,a,k-10^{n-1}a)+
\sum_{b=0}^{9} B_1\left(n-1,a,b,\left\lfloor\frac{k-b}{10}\right\rfloor\right).$$

The first term consumes a repeated $a$. Otherwise the **first** difference is nonzero, so trimming is finished and we can condition on the **last** digit $b$. This is a disjoint and exhaustive split. With $d$ the length of $K$,

$$R(K)=\sum_{n=2}^{d-1}\sum_{a=1}^{9} T(n,a,K-10^n a).$$

Every integer counted has its unique ordinary decimal expansion, with at least three digits and a nonzero first digit. Conversely its leading digit and tail place it in exactly one term.

## Size of the table

Cap each length-$n$ bound at $10^n-1$. This cannot affect any filling. For a fixed number $r$ of digits removed from the right and $n$ digits left to fill, write the corresponding $n$-digit block of $K$ as $q$. If the chosen left prefix is smaller, the bound is saturated. If it is larger the term is absent. If equal, the possible bounds are $q$ and $q-1$ according to the borrow from the $r$ low digits. Thus the memoized calculation has $O(d^2)$ states for a fixed alphabet and boundedly many transitions per state. This counts arithmetic operations on integers of up to $O(d)$ digits.

## Reproduction and scope

```sh
lake exe cache get
sh reproduce.sh
python3 check_rank.py
```

[Lean](A086918.lean) proves the base cases and recurrences as identities of finite sums over digit words, then `DifferenceRank.rank_correct` identifies the result with the cardinality of the qualifying natural numbers in $[0,K]$. The script prints target axioms and replays the module with `leanchecker`. The table size estimate is a written argument. [The Python implementation](check_rank.py) uses caching and compares against an independent string scan through 100,000 at every bound through 6,600 and sampled bounds thereafter. Pass [Dale’s table](https://oeis.org/A086918/b086918.txt) as a local filename to repeat the check of all 1,000 published ranks.

## Source and comparison

Murthy posed the question on 18 September 2003. Harvey P. Dale corrected and extended the [entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A086/A086918.seq) on 14 November 2019. Dale’s Mathematica code and [Sean A. Irvine’s Java implementation](https://github.com/archmageirvine/joeis/blob/41edae5afe0094b93994c340da6327014e4854dc/src/irvine/oeis/a086/A086918.java) filter individual integers. [A086919](https://oeis.org/A086919) asks for a minimum with a prescribed palindrome. The calculation here ranks the whole union directly, using standard digit counting and the two-end palindrome test. Searches on 28 December 2026 by ID, author, rank and palindromic adjacent differences found no earlier general rank formula. Independent review and historical priority are open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the recurrence, proof, Lean formalization and computational checks.
