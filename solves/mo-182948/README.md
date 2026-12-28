# Full windows in a uniformly shuffled multiset

[Will Schaefer’s question](https://mathoverflow.net/questions/182948) of 8 October 2014 asks for the probability of **at least one** window in a uniform word with $b$ copies of each of $a$ letters. Both parameters are positive. Take the width $m=a$ for pairwise distinct letters and $m=2a$ for a window seeing every letter. At width $a$ these two tests coincide.

The exact answers when $a=3,b=6$ are $1411979/1429428$ and $2858767/2858856$. Here is one recurrence for both probabilities. For the regime of large $b$, the last section gives an asymptotic equivalent for the failure probability at fixed $a$.

## Exact probabilities

Build the word from right to left. Keep a multiset of pairs $(c_i,g_i)$, one pair per letter. The count $c_i$ records copies used. The age $g_i$ is the distance to the nearest copy, starting at zero and capped at $m$. An absent letter has age $m$.

Start with weight one on $a$ copies of $(0,m)$. At each step use a fresh table initialized to zero. From each state of weight $v$ do the following for each distinct pair $(c,g)$ with $c<b$.

1. If the pair occurs $h$ times, select one occurrence and replace it by $(c+1,0)$. Increase all other ages by one, stopping at $m$.
2. If at least $m$ letters have been generated and every new age is less than $m$, discard the transition.
3. Otherwise add $hv$ to the weight of the resulting multiset.

After $N=ab$ steps let $B_m$ be the sum of the weights. The requested probabilities are

$$
P_a=1-\frac{(b!)^a B_a}{N!},\qquad
P_{2a}=1-\frac{(b!)^a B_{2a}}{N!}.
$$

Indeed, prepending a letter creates exactly one possible new window, at the left end. Its coverage is exactly the age test. The table retains precisely the histories with no success. At length $N$ the count caps force every multiplicity to be $b$. Each labeled word gives one history. Permuting the alphabet preserves all transitions and terminal tests, so forgetting the labels is valid provided the multiplicity $h$ is kept. There are $N!/(b!)^a$ equiprobable words. No independence of windows is assumed. The test on the length matters when $b=1$ and $m=2a$.

At most $\binom{(b+1)(m+1)+a-1}{a}$ multisets can occur, a polynomial bound in $b$ at fixed $a,m$. Two successive layers suffice.

## Verification

Run in this directory with the pinned toolchain and Python 3.10 or newer.

```sh
lake exe cache get
sh reproduce.sh
python3 windows.py
```

In [MO182948.lean](MO182948.lean), `FullWindows.mem_sample` describes the balanced sample space. The recurrence `ways` keeps a Boolean hit flag so it can count both the entire space and the successful words, testing multiplicities at the end. `denominator_pos` and `both` prove the probability formulas as exact rational ratios of these two counts for all parameters. `invariant` proves that relabeling preserves the counts. [windows.py](windows.py) uses the equivalent complement calculation above, dropping counts above $b$ and successful histories immediately. Direct generation and literal slices check both answers independently for 23 pairs with $1\le a\le6$ and $ab\le10$. Sorting and the asymptotic argument below are outside Lean.

## When the multiplicity is large

For $a=1$ both events are certain whenever their window fits. For $a=2$ a change of letter exists and extends to any requested width that fits. Fix $a\ge3$ and either width. The following gives the leading constant as well as the exponential rate.

Use the directed graph on strings of length $m-1$ missing at least one letter. An edge appends a letter $x$ and drops the first letter, provided the intervening length-$m$ word still misses some letter. Every avoiding word of length $N\ge m$ gives exactly one path. The graph is primitive. Repeating the last letter leads to a constant state. Constant states communicate using two letters, have loops, and from the constant state of the first letter of any target one can append that target. The row sums are at most $a$, with a strict inequality for states missing exactly one letter. Thus its Perron root $\rho$ satisfies $0<\rho<a$.

Track only the first $r=a-1$ counts. Set $f(x)$ equal to their coordinate vector for a single letter, with $f(a)=0$. Give an edge weight $\exp(z\cdot f(x))$ and call the matrix $M(z)$. Give the initial state the product of its letter weights and collect these in $u(z)$. The generating function for avoidance at length $N$ is

$$
G_N(z)=u(z)^T M(z)^{N-m+1}\mathbf1.
$$

Let $\lambda(z)$ and $E(z)$ be the simple eigenvalue continuing $\rho$ and its spectral projection near zero. Set

$$
C=\rho^{1-m}u(0)^TE(0)\mathbf1,\qquad
\Sigma=\nabla^2\log\lambda(0).
$$

Then as $b\to\infty$,

$$
1-P_m\sim\frac{C}{a^{a/2}\sqrt{\det\Sigma}}
\left(\frac{\rho}{a}\right)^{ab}.
$$

For example with $a=m=3$, classifying the two-letter states as equal or unequal gives the quotient matrix $\left(\begin{smallmatrix}1&2\\1&1\end{smallmatrix}\right)$ and $\rho=1+\sqrt2$.

### Why the local estimate holds

Analytic perturbation of a simple eigenvalue gives the leading term $C(z)\lambda(z)^N$ for $G_N$, with $C(0)=C>0$ and an exponentially smaller remainder uniformly near zero. This follows by isolating the Perron root with a contour and enclosing the remaining spectrum in a smaller circle. Symmetry of the letters gives $\nabla\log\lambda(0)=\mathbf1/a$ since the mean count of each letter is $N/a$ for every $N$.

For positive definiteness, normalize by a positive right Perron vector $h$ to form the stochastic matrix $P_{ij}=M(0)_{ij}h_j/(\rho h_i)$ and take its stationary chain. In a direction $v$ use edge reward $Y=v\cdot f(x)$ with stationary mean $\mu$. The limiting variance per step is $v^T\Sigma v$ by twice differentiating the log moment generating function. Indeed its tilted transition matrix is similar to $M(tv)/\rho$, so the same simple-eigenvalue expansion applies with an analytic prefactor nonzero at zero.

Solve $(I-P)g(i)=\mathbb E[Y-\mu\mid i]$, possible since the right side has stationary mean zero and the eigenvalue one is simple. The adjusted rewards $Y-\mu+g(j)-g(i)$ are martingale differences and change the sum only by a bounded endpoint term. Their common second moment is therefore the limiting variance per step. If it vanishes, each loop must have reward $\mu$. The last-letter loop forces $\mu=0$, and all the others force $v=0$.

On the Fourier torus the spectral radius of $M(i\theta)$ is strictly below $\rho$ except at zero. Otherwise equality in the triangle inequality for an extremal eigenvector forces every edge phase to be a common phase times the quotient of two vertex phases. To see this, the vector of absolute values satisfies $M(0)|v|\ge\rho |v|$, hence equality by the positive left Perron vector. All coordinates are then nonzero and equality holds in every row. The constant-state loops force every letter phase to equal the last letter’s phase, one.

Extract the coefficient with all tracked counts $b$ by integrating $G_N(i\theta)e^{-ib\sum_j\theta_j}$ against normalized torus measure. Compactness and the strict gap make the integral outside a neighborhood of zero exponentially smaller. Inside, the linear phase cancels and the exponent after removing $\rho^N$ is $-N\theta^T\Sigma\theta/2+O(N\|\theta\|^3)$. Positive definiteness supplies a Gaussian majorant on shrinking the neighborhood. Rescale by $\sqrt N$ and integrate to obtain

$$
B_m\sim C\rho^N(2\pi N)^{-r/2}/\sqrt{\det\Sigma}.
$$

Stirling’s formula gives $N!/(b!)^a\sim a^{N+a/2}(2\pi N)^{-r/2}$, proving the claim.

## Comparison and credit

[Per Alexandersson’s response](https://mathoverflow.net/a/182959) discusses an expectation. For one fixed length-$a$ window the favorable count also needs the $(N-a)!/((b-1)!)^a$ completions after the $a!$ orderings. Even the corrected expected number does not give the probability of a union of overlapping events. [Left to Solve’s statement review](https://github.com/lefttosolve2/open-math-agents/issues/381045) explains the restriction of the adjacent-change lemma to the two-letter case. For general multivariate transfer matrices see [Goldwurm, Macci, Vignati and Villa](https://arxiv.org/abs/2602.02391). The counting and spectral methods are established tools.

On 28 December 2026, searches by the original question, both window lengths, balanced words, multiset permutations, missing symbols and rainbow windows found no earlier solution of both balanced probabilities. Historical priority remains unproven. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks. Independent review pending.
