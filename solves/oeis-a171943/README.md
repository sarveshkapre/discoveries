# Angelini's digit recurrence always settles

Eric Angelini defined [A171943](https://oeis.org/A171943) on 25 September
2010. On 28 October Zak Seidov reported a constant tail for the two initial
ones and suggested this happens for any starting pair
([revision 12](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A171/A171943.seq)).

**Theorem.** Choose any two nonnegative integers $a_1,a_2$. Write $L(x)$
for the leading decimal digit of $x$, with $L(0)=0$. Then

$$a_{i+2}=a_{i+1}+(a_i\bmod 10)\,L(a_{i+1})$$

is eventually constant. The proof places no size bound on the seeds.
The final constant may depend on them.

## Finding an entrance with only 90 possibilities

The sequence from its second term is nondecreasing. Unless it becomes
constant, it must cross every sufficiently large threshold. Choose

$$p=10^{10+42m}>a_2$$

and consider the first term at least $2p$. Since one step adds at most
81, the preceding term lies in $[p,2p)$. Its leading digit is 1, so the
crossing actually adds at most 9. At entry the previous units digit
belongs to $0,\ldots,9$ and the overshoot belongs to $0,\ldots,8$.

We show that none of these 90 states can escape through the next 58
leading-digit intervals, irrespective of $m$.

## Skipping whole cycles

On $[dp,(d+1)p)$ record the state $(a,b)$ consisting of the previous
units digit and the current term minus $dp$. Because $10\mid p$, a step
with leading digit $d$ is

$$T_d(a,b)=(b\bmod10,\ b+da).$$

Offsets never decrease. Translating an offset by a multiple of ten commutes
with $T_d$. In particular, if a short run from a state $q$ returns to
$q$ with its offset increased by $r$ and $10\mid r$, that run can repeat
any whole number of times, translating the state by the corresponding
multiple of $r$. To justify a run inside the interval it suffices to check
its final offset is below $p$.

For example, with $d=2$ the state $(1,0)$ steps to $(0,2)$, then

$$(0,2)\to(2,2)\to(2,6)\to(6,10)\to(0,22).$$

This cycle adds 20. For any of our starting widths, skip $(p-20)/20$
copies. The three steps before the crossing then end at offset $p-10$.
The next step reaches offset $p+2$, so the entry in the next interval is
$(0,2)$.

## A certificate valid at arbitrarily large scales

Use $M=23\,284\,800$. Direct integer arithmetic gives
$10^{52}\equiv10^{10}\pmod M$. Thus the actual width $p$ is congruent
to the representative $w=10^{10}$ modulo $M$, with $p\ge w$. When the
leading digit passes 9, multiply both widths by ten. This preserves both
properties.

Each [certificate row](A171943.lean) supplies the starting state, three
short run lengths and a cutoff $c$. The checker first follows the prefix
to $q$. If both units digits there are zero and the offset is below $w$,
all subsequent increments vanish. Otherwise it verifies the following.

1. The cycle translates $q$ by a stride $r$ with $10\mid r$ and $r\mid M$.
2. The cutoff satisfies $c\le w$ and $r\mid(w-c)$, so $r\mid(p-c)$.
3. From $q$, the indicated tail ends below offset $c$ and one more step
   reaches or passes $c$. Skipping $(p-c)/r$ cycles translates this precise
   crossing to $p$. The resulting entry occurs in the next list.

The terminal list has no permitted successor. Lean checks coverage of the
initial rectangle and every transition in 430 rows over 58 intervals.
An unbounded sequence would require an impossible next entry.

## Reproduction and attribution

Run in this directory with elan and Python 3.9 or newer.

```sh
lake exe cache get
sh reproduce.sh
python3 check_certificate.py
```

`DigitProduct.entry` handles the first crossing.
`DigitProduct.Block.cross` proves that whole cycles can be inserted
without changing the exit. `DigitProduct.certificate_sound` works for
any accepted table. `DigitProduct.eventual_constancy` checks the supplied
one using kernel reduction. The Lean sequence starts at index zero.
No Python computation or unverified transition is a proof assumption.

The Python script regenerates all rows from repeated pairs of units digits.
It also runs the original two ones directly, compares the digest of
[Dominic McCarty's 10,000 terms](https://oeis.org/A171943/b171943.txt) and
reaches the pair $(500000,500040)$ at one-based indices 57,700 and 57,701.
This reproduces Seidov's numerical observation.

[Angelini's note](https://oeis.org/A171943/a171943.pdf) gives the rule.
The contribution here concerns the arbitrary seeds in Seidov's conjecture.
Searches for the identifier, recurrence, stopping index and constant on
28 December 2026 found no earlier universal proof. Independent review is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof,
Lean formalization, certificate generator and exposition.

The original [pull request #203](https://github.com/sarveshkapre/discoveries/pull/203) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
