# Dominating sets in triangular stacked prisms

Andrew Howroyd’s [A285880](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A285/A285880.seq) counts dominating vertex sets of $C_3\square P_n$. The path has $n$ vertices. A selected vertex covers itself and all its neighbours. The empty graph has one dominating subset, so we put $a_0=1$ before the source’s first term $a_1=7$.

Howroyd’s empirical recurrence holds for $n\ge8$, and also at $n=7$ with this convention.

$$
a_n=7a_{n-1}+3a_{n-2}+5a_{n-3}-a_{n-4}-3a_{n-5}-a_{n-6}-a_{n-7}.
$$

Seven is the smallest possible order for an eventual homogeneous linear recurrence with constant rational coefficients.

## Counting continuations

A triangle containing a selected vertex covers itself. A triangle with no selected vertices must be covered in each of its three positions by the corresponding vertices immediately above or below. Keep seven counts of ways to add $k$ more triangles.

* $s_1,s_2,s_3$ correspond to a last triangle with one, two or three selected vertices.
* $e_0,e_1,e_2,e_3$ correspond to an empty last triangle with zero through three vertices still requiring coverage.

At $k=0$ the vector is $(1,1,1,1,0,0,0)$. Write $g=3s_1+3s_2+s_3$ for the contribution of all nonempty next triangles. One more available layer gives the transformation

$$
T(s_1,s_2,s_3,e_0,e_1,e_2,e_3)
=(g+e_2,\ g+e_1,\ g+e_0,\ g+e_3,\ s_1+2s_2+s_3,\ s_2+s_3,\ s_3).
$$

For example, one outstanding vertex forces its position in the next triangle, and the other two positions can be selected independently. This gives $s_1+2s_2+s_3$. Starting in state $e_0$ models the top boundary, with no requirements and no coverage supplied to the first real triangle. Thus $a_n$ is the fourth component after $n$ applications of $T$.

Let $v_k$ be this vector after $k$ steps. Substituting the displayed rule gives

$$
v_7=7v_6+3v_5+5v_4-v_3-3v_2-v_1-v_0.
$$

Linearity propagates this equality to every later starting index. The first seven positive counts are $7,51,383,2865,21449,160579,1202181$.

## Generating function and minimality

With the empty graph included, put $A(z)=\sum_{n\ge0}a_nz^n$ and

$$D(z)=1-7z-3z^2-5z^3+z^4+3z^5+z^6+z^7.$$

The recurrence cancels every coefficient of $D(z)A(z)$ from degree seven onward. Multiplication using $1,7,51,383,2865,21449,160579$ gives

$$N(z)=D(z)A(z)=1-z^2-3z^4-z^6.$$

Thus the series starting at the first positive index is

$$A(z)-1=\frac{z(7+2z+5z^2-4z^3-3z^4-2z^5-z^6)}{D(z)},$$

as in Andrew Howroyd’s entry. Over the field of five elements direct multiplication gives

$$
\begin{aligned}
(2-z+z^2+z^3-2z^4+2z^5)D(z)\\
+(-1+2z^2-2z^3-z^4+2z^6)N(z)&=1.
\end{aligned}
$$

Any common factor of positive degree over the rationals would have a monic integral representative because $D$ is monic. Such a factor retains its degree modulo five, contradicting the identity. An eventual constant-coefficient rational recurrence of order $r$ gives a nonzero polynomial $Q$ of degree at most $r$ for which $QA$ is a polynomial. Therefore $D$ divides $Q$, and $r\ge7$. The displayed recurrence attains the bound.

## Verification

Run from this directory with elan and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_graph.py
```

[Lean](A285880.lean) counts membership triples at the $n$ layers and checks every closed neighbourhood, treating absent layers as empty. `TriangularPrism.initial` checks the starting counts. `TriangularPrism.recurrence` proves the recurrence from the subset definition, including the local reduction and the seven-component identity. The generating function and minimality are written consequences.

The script compiles with Lean 4.33.1 and [pinned Mathlib](lakefile.toml), prints the two axiom reports and replays the module with `leanchecker`. Both reports list only `propext`, `Classical.choice` and `Quot.sound`. The [independent enumerator](check_graph.py) checks all vertex subsets through six layers by their intersections with the closed neighbourhoods.

## Prior work and credit

Howroyd posted the sequence, recurrence and generating function in 2017. [Stephan Mertens’s 2024 paper](https://cs.uwaterloo.ca/journals/JIS/VOL27/Mertens2/mertens12.pdf) gives a general transfer method for cylinders and extends the tables for [A286514](https://oeis.org/A286514). The contribution here is the reduced triangular case, its explicit order-seven identity and the minimality argument. A later comparison on December 28, 2026 supersedes the original search conclusion. Saito’s result for paths of cliques already yields the generating function and minimal order. The written argument here corrects two terms omitted from the original numerator. The Lean recurrence is unchanged.

[Saito on paths of cliques](https://github.com/retortpasta/oeis-a285880/blob/e3a0a3258139f0ebdc92e677744ee29f28db9992/README.md) · [Numerator review](https://github.com/sarveshkapre/discoveries/pull/160#discussion_r5068667661)

Priority and statement comparison await independent review.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the argument, adapted the [earlier row-counting code](https://github.com/sarveshkapre/discoveries/pull/156), wrote the remaining code and ran the checks. This proof builds independently. OEIS, the cited paper and Mathlib retain their respective licenses.

The original [pull request #160](https://github.com/sarveshkapre/discoveries/pull/160) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
