# When greedy choices cost more than they save

Sarvesh Kapre, with assistance from OpenAI Codex · 13 December 2026

[Kevin O’Bryant’s question](https://arxiv.org/pdf/2312.10910#page=12) asks about maximizing the sum of $(a+1)^{-s}$ over sequences starting at zero with unique unordered sums of $h$ terms. Terms may repeat in a sum. A finite rival prefix beats an upper bound on the entire greedy sequence. It can always be continued by appending an integer greater than $h$ times its largest element.

## At exponent one

Two independent implementations certify orders 3 through 6. The [finite certificates](finite/README.md) extend the check to 7–16, 19–21, 23–29, 33, 34, 36, 58 and 88. These 29 orders include the three base cases used in the progression below.

For a greedy prefix of length $L$ ending at $W$ and $N\ge L$, the remaining terms up to index $N-1$ contribute at most $(N-L)/(W+2)$. Beyond that, the signed packing argument in [the finite proof](finite/README.md) bounds the rest by $h^2 / ((h-1)\binom{h}{\lfloor h/2\rfloor}\binom{N}{h-1})$. Both small-order implementations check uniqueness, reject every earlier choice and compare the bounds using outward rounding to multiples of $10^{-9}$.

| h | Skipped choices | Greedy upper × 10^9 | Competitor lower × 10^9 |
|---|---:|---:|---:|
| 3 | 77,886 | 1,838,442,840 | 1,840,307,614 |
| 4 | 16,203,658 | 1,741,994,334 | 1,741,996,574 |
| 5 | 3,744,426 | 1,687,870,787 | 1,687,874,564 |
| 6 | 889,194 | 1,656,391,582 | 1,656,405,586 |

## Throughout an interval of exponents

For each $h=30n+28$ with $n\ge 0$, a single rival for that order works throughout $1\le s\le2$. The [progression argument](finite/progression.md) uses the [earlier greedy identities](../greedy-bh-sequences/README.md) and separate finite checks at 28, 58 and 88. The comparison itself is a computer-assisted argument with no Lean formalization or independent review. These checks do not determine every order or the critical exponent.

## Replay

Use Python 3.10 or later, Node 18 or later and a C++20 compiler. Run with assertions enabled.

    python3 -IB check_small.py
    node independent.mjs
    cd finite
    python3 -IB regression.py
    python3 -IB check.py
    python3 -IB progression.py

[Python](small.txt) · [JavaScript](node.txt) · [C++ coverage](finite.txt) · [Small regressions](regression.txt) · [Progression endpoints](progression.txt)

The 20,915,164 skipped choices checked by both implementations are intermediate computations. The two implementations and the overlapping base cases are counted only once in the finite result.
