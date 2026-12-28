# Verification of the four matching rules

This is the application of the [period criterion](README.md) to [A368121](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A368/A368121.seq). The coordinates below are the integer grid indices before circular enumeration. Enumeration conjugates the permutation by a relabeling and hence preserves periods.

The source definitions are Pfoertner’s [strip and reassignment program](https://www.randomwalk.de/sequences/a367150_PARI.txt) and [first sector program](https://www.randomwalk.de/sequences/a368121_PARI.txt). We use exact real arithmetic for their geometric rules. Write $c=\sqrt2/2$, $\alpha=\sqrt2-1$, $U=1+\sqrt2$, $r(x)=[\alpha x]$ and $s(x)=[cx]$, with brackets denoting nearest integer.

## 1. The strip and its symmetrization

The original strip map $P$ consists of three shears,

$$k=j+r(i),\qquad u=i-s(k),\qquad P(i,j)=(u,k+r(u)).$$

Indeed, in the program the vertical strip coordinate before rounding is $j+\alpha i$. Substituting its rounded value $k$ into the expression for the first output coordinate gives $i-ck$ before rounding. The second is then $k+\alpha u$. There are no half-integer ties. The shears give $P^{-1}=JPJ$ by reversing the operations, and $P$ is odd.

Let $C=\cos(\pi/8)$ and $D=\sin(\pi/8)$. The error of $P$ relative to the ideal eighth-turn $L$ is strictly less than $C$. To see this, put

$$e=\alpha i-r(i),\quad d=ck-s(k),\quad f=\alpha u-r(u).$$

These lie strictly between $-1/2$ and $1/2$. Since $\alpha c=1-c$, we have $f=e+\sqrt2d-\ell$ for some integer $\ell$. Measure the displacement in the common frame obtained by rotating the input through $\pi/8$ and the output through $-\pi/8$. Its components are

$$D(f-e+2\ell),\qquad -C(e+f).$$

For $\ell=0$ the norm is bounded by $C(|f-e|+|e+f|)<C$. Otherwise $\ell=\pm1$, $f-e$ has the opposite sign to $\ell$, and $|f-e|>1-c$. Hence the squared norm is strictly less than $D^2(1+c)^2+C^2 c^2=C^2$.

Let $W$ be the union of the open sector $(-3\pi/8,\pi/8)$ and its opposite. The only grid point on their boundary lines is the origin. The first kaleidoscope map $K$ fixes zero and uses $P$ on $W$ and $RPB$ elsewhere. This is the eight-case source rule after replacing the inverse by $JPJ$ and using oddness. In particular $K$ commutes with quarter-turns and inherits the strict displacement bound.

**Reversibility.** Take $p\in W$. The reflection $JL$ preserves $W$. If $JKp\in W$, then $KJKp=PJPp=Jp$. Otherwise a boundary separates $JLp$ from $JKp$. Reflect $JLp$ across that boundary. This only decreases its distance to $JKp$, already less than one. The reflected point is $Rp$ or $Bp$ because the axis of $JL$ is at $-\pi/8$ and the boundary is at $\pi/8$ modulo $\pi/2$. Both points being integral, $JKp=R^{\pm1}p$. Commuting $K$ past that rotation and using $JR=R^{-1}J$ gives $KJKp=Jp$ again. The other sectors follow by quarter-turns. Thus $K$ is bijective with inverse $JKJ$.

## 2. Why reassignment respects the symmetries

A unit square is stable when its four $K$-images form a unit square. The finite verification below establishes three facts at every lattice point.

* There is at most one incident stable square.
* Its image order is counterclockwise, with a positive horizontal input step going either right or up.
* The test for three distinct componentwise absolute differences in the PARI program recognizes exactly these squares.

For a stable square let $z$ be the output center minus the ideally rotated input center. For either orientation just identified, the four corner errors are $z$ plus a square of four vectors of radius $\sqrt{1-c}$. For the rightward orientation their directions are $-\pi/8$ modulo $\pi/2$, for the upward one $\pi/8$ modulo $\pi/2$. The other two cyclic assignments have mean squared error $\|z\|^2+1+c>1$, so cannot win.

For either possible winner, the maximum squared error equals $\|z\|^2+1-c$ plus twice the largest dot product with the corresponding four vectors. The two maxima tie only on directions at multiples of $\pi/4$, or at zero, by the angular bisectors. None is possible. The unrotated centers have both coordinates half-integral. Each rotated coordinate is an integer multiple of $1/\sqrt2$, while the sum and difference of the rotated coordinates are odd multiples of $1/\sqrt2$. Thus neither coordinate of $z$ vanishes and their absolute values differ.

The unique minimizing cyclic assignment therefore coincides with the program’s choice between the old matching and an adjacent shift. Disjointness allows the changes simultaneously. They preserve the bound $<C$ and commute with quarter-turns. They also preserve reversibility. The paired cells $(g,h)$ are carried to $(Jh,Jg)$ on reversing a matched pair, since $KJK=J$. This symmetry preserves distances because $LJ=JL^{-1}$, and bijects the cyclic assignments. Uniqueness transfers the new matching to itself, giving $FJF=J$. This proves rules (1)–(3).

## 3. Exhaustion of the local neighborhoods

[check_local.py](check_local.py) certifies the following small enumeration. Its `Q` type stores two rational coefficients. Signs with opposed coefficients reduce to comparing rational squares. No radius bound on the input is used.

**A neighborhood entirely under one formula.** A quarter-turn reduces it to $P$. Use $e,d$ from section 1 and $E=e+\sqrt2 d$. For the nine offsets $(a,b)$ with coordinates in $\{-1,0,1\}$ set

$$h=b+[e+\alpha a],\qquad v=a-[d+ch].$$

The output, relative to the same integral anchor $(i-s(k),r(i)+s(k))$ for all nine points, is

$$(v,\ h+[E+\alpha v]).$$

This follows by subtraction in the three shears. We have $|h|\le2$ and $|v|\le3$. Partition the open ranges of $e,d,E$ at all half-integer cuts for the three brackets, using these bounds. No attainable phase lies at a cut, since each argument differs by an integer from an irrational multiple of an integer. Retain triples of open bins where the sum of the first bin and $\sqrt2$ times the second intersects the third. Each bracket is constant on such a box, so the three separate midpoints suffice. `plain` retains 79 boxes and `inspect` checks the three properties from section 2.

**A neighborhood spanning a boundary.** Rotate by a multiple of $90^\circ$ so that the boundary is $y=\alpha x$ and the center has nonnegative first coordinate $i$. Its distance in the vertical coordinate from this line is at most $1+\alpha$. Write $j=r(i)$. Thus the center is $(i,j+b_0)$ with $|b_0|\le1$. If $i<3$, all such centers lie in the small box examined by `small`. For $i\ge3$, throughout $|a|\le1$, $|b|\le2$ about $(i,j)$, the other sector test $i+a+\alpha(j+b)>0$ holds.

Here are the exact formulas used by `Phase.plus` for input $(i+a,j+b)$ and output relative to $(j,i)$. They follow from $\sqrt2j=i-j-Ue$ and $\alpha j=i-2j-Ue$.

* If $b-\alpha a-e<0$, put $h=b+[e+\alpha a]$, $v=a-[ch-Ue]$. The output is $(v,h+[\alpha v-Ue])$.
* Otherwise put $h=-a+[\alpha b-Ue]$, $v=b-[ch+Ue]$. The output is $(-h-[e+\alpha v],v)$.

Every comparison is affine in $e$ once the earlier rounding results are fixed. Starting from $(-1/2,1/2)$, `Phase` evaluates at an interior point and splits whenever either endpoint of a rounding bin or a sign test cuts the current open interval. It checks the three centers $b_0=-1,0,1$ on every resulting interval. The combined scan, including the next section, has 19 leaves. A cut $e=a+b\sqrt2$ could occur only if $b=i$ and $a=-i-j$ are integers with $i\ge3$. None of the interior cuts passes this test. The direct check of the 49 centers in $[-3,3]^2$ handles the small box.

## 4. An axial reflection forces zero drift

By quarter-turn symmetry, rule (4) is equivalent to $Fp=Jp\Rightarrow F^2p=Rp$. By central symmetry suppose $p=(i,-j)$ with $i\ge0$. Then $\|Jp-Lp\|=2C|\alpha i-j|<C$, so $j=r(i)$. The origin is fixed. The small check rules out the premise at $(1,0)$ and $(2,-1)$.

For $i\ge3$ the entire neighborhood of $(i,-j)$ uses $P$. In output coordinates relative to $(i,j)$ its formula at offset $(a,b)$ is

$$h=b+[e+\alpha a],\qquad v=a-[ch],\qquad (v,\ h+[e+\alpha v]).$$

The central image is $(i,j)$. Let $\delta=1/2-\alpha$. The same interval scan in `Phase.verify` gives this table, with lower-left offsets measured from $(i,-j)$.

| Phase | Stable cell at the lower point | Additional conclusion |
|---|---|---|
| $e<-\delta$ | $(-1,0)$, upward orientation | |
| $-\delta<e<\delta$ | none | No stable cell at $(i,j)$ and $K(i,j)=(j,i)$ |
| $e>\delta$ | $(0,-1)$, upward orientation | |

The endpoints are unattainable. In the outer two cases write $\varepsilon=\operatorname{sign}(e)$. The input and output center offsets are $(\varepsilon/2,-\varepsilon/2)$ and $(\varepsilon/2,\varepsilon/2)$ relative to the respective central points. Hence

$$z=(\varepsilon(1/2-c)+ce,\ \varepsilon/2-(1+c)e).$$

Its second coordinate is $-U$ times the first. This is one of the upward orientation’s four error directions. Its largest dot product is strictly larger than the other orientation’s, so the central match changes. The premise $Fp=Jp$ therefore forces the middle line of the table, where both matches survive and $F^2p=(j,i)=Rp$. This proves the last rule.
