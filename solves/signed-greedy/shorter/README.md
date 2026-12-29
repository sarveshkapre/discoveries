# Looking for a shorter sum-one counterexample

**29 December 2026.** [Five coefficients suffice](../examples/quint/README.md)
for unbounded gaps. This family uses much larger coefficients than the boxes
below. The minimum for any such rule is between three and five.
If we limit the absolute value of each coefficient to 16, [the larger
calculation](height16/README.md) shows that six is the minimum.

**28 December 2026.** The [larger tables](height14/README.md) now cover
442,668 rules. They include the original boxes below. The [18-term
argument](../Observations.md) also proves that the particular sequence
in the counterexample cannot come from any shorter sum-one rule.

## Original boxes

**27 December 2026.** In the original boxes, no rule with the prescribed
initial terms and fewer than six coefficients gave a counterexample.
The separate six-coefficient result is in `../checks/Counterexample.md`.

## What the finite computations rule out

For each length \(m\) and height \(H\) below, enumerate *all* integer vectors of length
\(m\) with sum 1, nonzero endpoints and \(|c_i|\le H\) for every coefficient.
Every surviving run in these boxes has eventually periodic gaps.

| Length | Height | All vectors | Pivot theorem | Explicit period certificate |
|---:|---:|---:|---:|---:|
| 3 | 18 | 955 | 347 | 608 |
| 4 | 9 | 4,038 | 1,248 | 2,790 |
| 5 | 6 | 14,259 | 4,709 | 9,550 |
| Total | | 19,252 | 6,304 | 12,948 |

The pivot theorem ([periodic_of_pivot](../lean/Residue.lean)) applies whenever all but at
most one of the coefficients before the last are divisible by the absolute value
of the last coefficient. The theorem concerns surviving sequences. It does not
assert survival for the last coefficient 1. The remaining rows have explicit
certificates. A certificate gives a period, which need not be the least period.

Run `sh verify.sh` in this directory. The only files needed are `verify.sh`,
`coverage.py`, `replay.cpp` and the three `witness-*.txt` tables. The original
successful run is recorded in [checked.log](checked.log). The independent replay
tested 3,408,534,955 terms in total, including seeds counted separately for each
vector. It rejected a deliberately incorrect one-step period. The checker uses
signed-integer-overflow sanitization. These are computational certificates, not
Lean formalizations.

## A second way to replay the certificates

[verify_gaps.cpp](verify_gaps.cpp) evaluates each trial from the gaps and the prefix sums of the coefficients. It uses a sliding array in place of the first checker's circular tables. Run the coverage check above first. In this directory run

~~~sh
c++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all verify_gaps.cpp -o verify_gaps
cat witness-3-18.txt witness-4-9.txt witness-5-6.txt | ./verify_gaps
~~~

Both implementations agree on all 12,948 certificates. The [second replay](checked-gaps.txt) used 6,035,290,111 trials. Its largest backward lookup was 382, its largest new mark distance ahead of the trial was 730 and its largest accepted gap was 38 **in the replayed prefixes**. The false record shown in [verify.sh](verify.sh) fails this second check as well. The sets of pending marks differ at offset 10.

## Why the certificates imply periodicity

Each row records \(m,c_0,\ldots,c_{m-1},n,p\). The checker starts from
\(0,1,\ldots,m-2\), the translation of Thanh's prescribed seed by minus one.
It evaluates the original linear form for every attempted candidate and stops
after \(n+p\) terms. Compare the states after \(n\) and \(n+p\) terms, translating
each endpoint to zero.

* The most recent \(m-1\) terms must agree.
* The pending marks strictly ahead of the endpoint must agree.
* The chosen integers back to distance \(R\) must agree. Here \(R\) is the greatest
  backward distance of any trial mark from the preceding term during the last
  \(p\) steps, or zero if none looks back.

These equalities force the same trials and outcomes on replay because the
coefficient sum is one. Every new backward interval uses only previously
retained terms and the new term, and all pending marks update by translation.
Thus the last \(p\) steps repeat indefinitely. This is the finite-state criterion
of Thanh's Proposition 6.1 and Remark 6.2.

The checker stores absolute coordinates in two circular arrays of width 4096.
It rejects any trial looking back that far, any attempted gap that large and any
mark extending that far ahead of the candidate. Chosen coordinates in the last
4096 positions therefore cannot collide. Simultaneously pending forward marks
are strictly ahead and less than 4096 away, so they cannot collide either.
A stale slot is never accepted just because its index matches, since lookups
compare the full integer coordinate. Independent code in `coverage.py` enumerates
the coefficient boxes, checks each row's shape and bounds and verifies exact
set equality, excluding duplicate and missing rows.

## Scope

The tables contain the complete witnesses. Rechecking them requires only
the supplied verifier and Python coverage test. Exploratory searches outside
these boxes did not establish any exclusion.

## What we can prove beyond these boxes

* [Last-two.md](Last-two.md) excludes every shorter rule ending in 2 or −2, even with an arbitrary increasing seed. The argument also applies at unbounded lengths when exactly three earlier coefficients are odd and the greatest common divisor of their index differences is at most two. See the [recurrence check](check_two.py) and [output](two-test.txt).

* [Remote-marks.md](Remote-marks.md) proves that unbounded gaps require
  unbounded forward mark distances. In particular all proper prefix sums
  of one sign guarantee periodicity, including several vectors outside the
  modular pivot theorem. For triples, see the corollary there. The parity argument above rules out both choices of last coefficient of absolute value two.
* [One-unit-change.md](One-unit-change.md) gives a five-coefficient rule
  whose prescribed seed has alternating eventual gaps but changing the fourth
  initial term by just one creates gaps \(1+9\cdot3^j\), with lower and upper
  densities \(1/2\) and \(3/5\). This isolates the role of the seed. The changed
  seed is outside Conjecture 1.20. Run `python3 -B one_unit.py` for an exact
  check through term 531,559 from the changed seed.

No assertion of priority or independent peer review is made for this folder.
