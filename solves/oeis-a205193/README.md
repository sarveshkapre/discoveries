# Clockwise rises on binary rectangles

R. H. Hardin proposed two recurrences for **arbitrary width** in
[OEIS A205193](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A205/A205193.seq) (January 23, 2012).
Both hold on their positive-index domains. The key is to record where a
binary label is repeated along successive diagonals. All but the two ends
of the rectangle can then be processed with a single integer of memory.

For $n,k\ge1$, let $A(n,k)$ count binary $(n+1)\times(k+1)$ arrays. Read
each unit face clockwise, including the closing edge. Count its strict
increases. Two faces sharing an edge must have different counts. Write
$a_n=A(n,k)$ with $k$ fixed. Then

- For odd $k$ and $n\ge\max(3,2k)$,
  $$a_n=2a_{n-2}+a_{n-k-1}.$$
- For even $k$ and $n\ge 2k-1$,
  $$a_n=a_{n-1}+\sum_{j=2}^k(-1)^j a_{n-j}.$$

The table starts at 1. When $k=1$ the first rule uses $a_0$ at $n=2$.
[The separate entry A205187](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A205/A205187.seq) gives $a_1=16$,
$a_2=24$ and $a_n=3a_{n-2}$ for indices within the sequence.
Extending the array definition to a single row gives $a_0=4$, which
**fails** the proposed equation at $n=2$. We do not assign the convenient
but artificial value 8 there. The bounds matter even away from this case.
For $k=3$, $a_5=292$ whereas $2a_3+a_1=296$.

## 1. From faces to two sets of marked diagonals

A binary face has zero, one or two rises. Call one rise ordinary.
A face is exceptional precisely when both pairs of opposite corners
agree. It is then constant or alternating. Two exceptional faces sharing
an edge have the same rise count, since that edge determines which kind
they are. Thus the rule is equivalent to ordinary and exceptional faces
alternating in a checkerboard. There are two disjoint phases, including
on a single face.

Number array entries $(i,j)$ from $(0,0)$ to $(n,k)$. Fix the parity $e$
of $i+j$ at the upper left corner of ordinary faces. Equalities on the
exceptional faces say exactly that

- entries with $i+j\equiv e\pmod2$ are constant along each line $i+j=p$,
- the other entries are constant along each line $i-j=q$.

Indeed every consecutive pair on such a diagonal is joined through an
exceptional face. Conversely, assigning a bit to each of these lines
satisfies every exceptional face. Write $S_p$ and $D_q$ for the bits.
Indices in either family run in steps of two.

Put $L=n+k-1$. At positions $0,\ldots,L-1$ make two kinds of marks.

- Mark $X$ at $p$ if $S_p=S_{p+2}$. The available positions have parity $e$.
- Mark $Y$ at $r=q+k-1$ if $D_{q-1}=D_{q+1}$. Here $q\equiv e\pmod 2$.

Both lists of diagonal comparisons run through exactly those positions
in the stated range with the indicated parity. The two initial bits and
the marked sets recover the array, since an unmarked comparison flips
the bit. Thus each admissible marking has multiplicity four.

An ordinary face at $(i,j)$ forbids marking **both**
$p=i+j$ and $r=i-j+k-1$ in their respective colours. Solving for $i,j$
shows that, subject to the parities, these forbidden pairs are precisely

$$|p-r|\le k-1,\qquad k-1\le p+r\le 2(L-1)-(k-1).$$

There is no constraint on pairs of the same colour.

## 2. The two ends and the middle

It suffices to count $n\ge k-1$ with $n\ge1$. Each argument of the
claimed recurrences is in this range. Give each end the outermost
$k-1$ positions, leaving $n-k+1$ positions in the middle. For a pair
that is not wholly in one end, the sum inequalities are automatic.

**Odd $k=2w+1$.** Both colours occur on the same parity of positions.
Keep only those sites and count distances in the resulting list.
Opposite colours conflict within distance $w$ outside the end corrections.
There are $w$ sites at either end. Number them $1,\ldots,w$ from the
outside inward. In the left end the underlying positions are
$e+2(i-1)$. Thus if $a,b$ are the largest marked indices in the two
colours, with 0 for an absent colour, the exact restriction is

$$a+b\le w+1-e.$$

This follows by applying the lower sum inequality to the largest pair.
For the right end use the reflected parity $e'=(L-1-e)\bmod 2$ instead.
There are $m=\lfloor(L+1-e)/2\rfloor-2w$ middle sites.

**Even $k$ and $w=k-1$.** Keep all positions. Each site offers just one
colour, alternating from site to site. Again the distance bound is $w$.
Each end has $w$ sites. The end restriction is $a+b\le w$ for the two
maxima. Indeed two local indices of opposite colours have odd sum, and
conflict when that sum is at least $w+2$. Index 0 still means absence.
Now $m=n-k+1$.

At either end, fixing the maxima leaves every earlier available site of
each colour free. The number of choices at a positive maximum $u$ is
$2^{u-1}$ in the odd case or $2^{\lfloor (u-1)/2\rfloor}$ in the even
case. Absence contributes one choice. In the even case use only maxima
of the correct parity for each colour.

## 3. Why one integer of memory suffices

Scan the middle from left to right. The active sites are the last $w$
sites already visited, numbered $1,\ldots,w$ from oldest to newest.
For each colour keep only its most recent index, with 0 for absence.
An empty site changes $t$ to $(t-1)_+=\max(0,t-1)$. A new mark is
allowed if the opposite colour is absent, and leaves only its own colour
at index $w$. For $w=0$ there is no memory.

Let $E_0$ represent no active mark, and $E_t$ for $t>0$ one active colour
with maximum $t$. At odd $k$ the two single-colour counts agree by
interchanging colours in the middle and the right end. At even $k$ the
index determines the colour relative to the next site. For these states
the one-step operator is

$$T E_t=E_{(t-1)_+}+c_t E_w.$$

For odd $k$, $c_0=2$ and every other $c_t=1$. For even $k$, $c_t$ is 1 at
even $t$ and 0 at odd $t$. To see the latter rule, the distance from
index $t>0$ to the next site is $w+1-t$. It is odd precisely when $t$ is
odd, in which case the offered colour conflicts.

**Boundary identity.** A pair of maxima $(a,b)$ may be represented, for
counting continuations, by the signed vector

$$E_a+E_b-E_0.$$

If a colour is absent, this is immediate. If both are active, the only
possible next middle site is empty. The signed vector gives exactly this
update because $c_a+c_b-c_0=0$. For even $k$ this uses the opposite
parities of the two maxima. Thus the identity propagates until the
right end.

It remains to check the identity when the two ends meet. In the right
end let $x,y$ be the respective maximum indices of the colours opposite
the two active ones, numbered from the far end inward. A conflict
occurs just when $a+x>w$ or $b+y>w$, since the two corresponding distances
are $2w+1-a-x$ and $2w+1-b-y$. The two failures cannot occur together.

- For even $k$, the two end sums are both at most $w$.
- For odd $k$ each sum is at most $w+1$. After even one middle step the
  active sum is at most $w$. If the middle is empty and $w>0$, the two
  outer parities cannot both be zero. Otherwise the first position
  after the left end, $2w$, is retained and the last retained position
  is $L-1$. Having exactly $2w$ retained positions would force $L=4w-1$,
  contradicting $L\ge4w$. For $w=0$ all maxima are zero.

Consequently the joint compatibility indicator is the sum of the two
single-colour indicators minus one. Summing over all right-end choices
proves the boundary identity, including when the middle is empty.
For even $k$ the right end sees a conflict only with a local index of
the same parity as $t$, as is also clear from the distance formula.

For each phase the number of markings is therefore $R(T^m V)$, where $V$
sums the signed vectors over the left-end choices and $R$ counts
compatible right-end choices on each basis vector. At even $k$ both
ends are independent of $n$, since only relative parity matters. At
odd $k$ they are fixed on each parity class of $n$.

## 4. Extracting the recurrences

Unwinding the countdown from the last state gives

$$T^w E_w=E_0+\sum_{j=1}^w c_j T^{j-1}E_w.$$

Apply $T-I$ and use $(T-I)E_0=c_0 E_w$. The resulting operator identity is

$$T^{w+1}-T^w=c_0 I+\sum_{j=1}^w c_j(T^j-T^{j-1}).$$

It holds first on $E_w$, then on every state, since
$E_{j-1}=T E_j-c_j E_w$ for $j\ge1$.

For odd $k$ the sum telescopes and $T^{w+1}=2T^w+I$. Raising $n$ by
two adds one middle site in each phase. Starting at $n-k-1$ therefore
gives exactly the odd recurrence. For even $k$ only the even $j$ survive
and $w=k-1$ is odd. This gives

$$T^k=T^{k-1}+I+\sum_{j=1}^{(k-2)/2}(T^{2j}-T^{2j-1}).$$

Raising $n$ by one now adds one site. Starting at $n-k$ gives the even
recurrence. In both cases sum the two phases and multiply by four for
the initial bits. This completes the proof.

## Checks and scope

Run in this directory with the pinned Mathlib and Lean 4.33.1.

```sh
lake exe cache get
sh reproduce.sh
python3 check_rectangles.py
```

- [Lean](A205193.lean) checks the face tests, diagonal coordinate inequalities
  (`diamond`), exclusion of double failure (`seam`), propagation of the
  signed identity (`compress`), and the two operator recurrences for
  arbitrary boundary weights (`odd_width`, `even_width`). For A205187
  `TwoColumns.initial` and `TwoColumns.recurrence` start from the actual
  binary arrays. The general diagonal bijection, boundary enumeration
  and conversion of site counts into row indices are proved in the text.
- [Python](check_rectangles.py) independently builds arrays by rows,
  checking the original clockwise rule for $1\le k\le7$ through $n=3k+2$.
  It also compares the compressed counts with the recurrences through
  $k=24$. The optional argument is a local copy of
  [Hardin's table](https://oeis.org/A205193/b205193.txt).
  `python3 check_rectangles.py b205193.txt` matched all 1,300 values on
  December 27, 2026. The file's SHA-256 was
  `1f021ed65948e687067788c74986b1363c5eaa6291be4fe10737f427a79cff57`.

## Prior work and credit

Adrian Perez Fontelles treated columns 3 through 6 in September 2026. The contribution here is the general law for arbitrary width. [Earlier columns 3–6](https://github.com/astrafala/Conjectures/blob/main/papers/04501-05000/04780-PROOF.pdf)

Hardin recorded the rectangle conjectures in 2012. The width-two
parameter already has a Fibonacci description in A205193. For the
square diagonal, [artnoage's November 28 proof](https://github.com/lefttosolve2/open-math-agents/pull/43373)
of Barker's A205186 conjectures uses the checkerboard and diagonal
description. See also [the refactor](https://github.com/lefttosolve2/open-math-agents/pull/162592).
That argument counts squares as the side varies. Here the width stays
fixed while the height varies. The contribution is the signed boundary
calculation and the resulting proof for all rectangular widths. The
related column entries and the two cases count as one result.

Identifier searches for A205186–A205193 and searches for clockwise edge
increases, adjacent subblocks and rectangular arrays found no prior proof
of the general law on December 27, 2026. Historical priority and statement
alignment remain open to independent review. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the rectangular proof, adapted the finite
tuple split from [PR #156](https://github.com/sarveshkapre/discoveries/pull/156),
wrote the exposition and code, and ran the checks.

The original [pull request #164](https://github.com/sarveshkapre/discoveries/pull/164) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
