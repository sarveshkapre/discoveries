# What remains of the hereditary argument

Let the cost of a finite graph be the minimum number of edges whose deletion makes it bipartite. Restricting a cut to a subgraph cannot raise its cost, so for a bound depending only on the number of vertices one can test induced subgraphs.

## A correction about the proposed blocks

The original approach looked for finite graphs with unbounded chromatic number, order at most $t^2$ and cost at most $s/t$ on each set of $s$ vertices. For every $t\ge4$, **these blocks have at most four colors**. The proof in the paper works more generally for order at most $t^r$, giving $2r$ colors for each fixed integer $r\ge2$. The module [HereditaryPeeling.lean](HereditaryPeeling.lean) verifies the obstruction. Even an arbitrarily large exponent does not help if it is fixed while the desired number of colors tends to infinity.

The following calculation explains the original choice of scale. For a positive integer $i$, put $k=2\cdot 4^i$. With $t^2\ge k$ and more than $ki$ colors required, partitioning the vertices into $k$ nearly equal sets would leave a set requiring more than $i$ colors. Its size would be at most $\lceil t^2/k\rceil\le t^2/4^i$. On any $s$ of its vertices the cost would be bounded by $s/t\le 2^{-i}\sqrt{s}$. In a disjoint union over $i$ the coefficients would sum to one. This explains the conditional calculation and also why it supplies no examples. A cost bound of $\sqrt{s}$ alone does not give the smaller linear bound used in the obstruction.

## Two reductions with different quantifiers

Suppose that **for every** diverging nonnegative rate $f$ there were finite graphs with arbitrarily high chromatic number and the hereditary bound $f$. For a given $f$, apply this statement separately to
$$
f_i(n)=\left\lfloor 2^{-i}\inf_{m\ge n} f(m)\right\rfloor,\qquad i\ge1.
$$
Choose one graph needing more than $i$ colors at each rate. A finite subgraph on $n$ vertices of their disjoint union costs at most $\sum_i 2^{-i} f(n)=f(n)$. Conversely, compactness for graph colorings gives finite subgraphs of unbounded chromatic number in a graph of infinite chromatic number. The universal premise fails by the [external resolution of Erdős problem 74](https://github.com/tadamcz/erdos74/tree/e127ee587c7c91267eecdb3569443d2b0ad64b52). The argument does not give this equivalence at a single fixed rate.

In contrast, if one had finite graphs of unbounded chromatic number with hereditary slopes $\epsilon_i$ decreasing to zero, the disjoint union would give a bound of $o(n)$ without a prescribed rate. Indeed, let $B_I$ be the sum of the costs of the first $I$ graphs. The cost on $n$ vertices is at most $B_I+\epsilon_{I+1}n$. First divide by $n$ and take a limit superior, then increase $I$.

## A general lower bound

In an optimal cut, let the two sides have chromatic numbers $a,b$. Then $a+b\ge\chi(G)$. A graph needing $a$ colors has at least $\binom a2$ edges since every pair of color classes in a minimum coloring must share an edge between them. Balancing $a,b$ gives
$$
\beta(G)\ge\binom a2+\binom b2\ge\left\lfloor(\chi(G)-1)^2/4\right\rfloor.
$$
Complete graphs attain the bound. These observations supplement the paper and carry no claim of historical priority.
