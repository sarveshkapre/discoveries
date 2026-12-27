# Divisibility thresholds for colored binary partitions

This companion belongs to the 27 December 2026 edition. The two Lean directories reproduce the [public proof source](https://github.com/sarveshkapre/discoveries/tree/4cf1b171c8181ebd78e8d69532d97677cd971c7c/solves/binary-partition-thresholds) without changing its statements. The new Python checks are included in `arithmetic/`.

## Three points to check while reading

1. **Eleven colors, page 2.** Why can a multiple of 16 occur but a multiple of 32 never occur? The four groups of residues separate the low digits of the index. Only the parity of the trailing-zero count of the quotient remains.
2. **The exceptional case, page 7.** Equality of set sizes does not establish periodicity. The two entire polynomial sets at depths 13 and 15 agree. At both depths the color digits have run out. From there, the same transition acts on both sets. The branch at 274 accounts for the missing direction, attainment.
3. **The boundary of the result, pages 8–13.** The test for a fixed power of two works even above 512. The explicit lists stop at 512. Reaching a multiple of 512 does not imply unbounded valuation for that color.

## Checks that do not need Lean

From this directory, use ordinary Python 3.9 or newer with assertions enabled. No downloads or third-party libraries are needed. The two scripts from the original manuscript agree with the printed listings.

```sh
python3 -IB threshold/verify.py
python3 -IB threshold/verify64.py
python3 -IB arithmetic/examples.py
python3 -IB arithmetic/repeat.py
python3 -IB arithmetic/layers.py
python3 -B arithmetic/disjoint.py
python3 -B arithmetic/perturb.py
```

The first two checks visit 290, 1,413 and 3,882 pairs, respectively, across the moduli 16, 32 and 64. The third check computes coefficients by truncated multiplication of the generating series. In particular, its 65,024 comparisons of the doubling law are finite examples. A missing hit within a tested range is never taken as proof of avoidance. The fourth check reconstructs the two-cycle by direct binomial convolution. The last three test the classifications and their sensitivity to an incorrect exception.

### Rebuilding the higher layers

The program `layers.py` uses the argument of pages 11–12. It reconstructs the polynomial factors by division and checks the coefficients of the cleared identity. It represents each family on page 9 as a set of numbers of the form a + b·4ʲ, with optional further multiplication by a power of two. A step on input bit u replaces the set L by the set of w for which 2w + u belongs to L. When b is odd, the case j = 0 must be handled separately. The process visits both successors of every reachable state and checks the stopping conditions whenever the window is zero.

| Modulus | Initial residue classes | Reachable states | Zero-window states |
| ---: | ---: | ---: | ---: |
| 64 | 32 | 3,900 | 107 |
| 128 | 64 | 15,931 | 252 |
| 256 | 128 | 57,589 | 402 |
| 512 | 256 | 220,627 | 811 |

The two counts at modulus 64 are for different state spaces. Appendix B tracks the word for 137 colors. The second program tracks the cumulative family for every shifted color count. The auxiliary word zero matches the convention in the Lean tables. The paper concerns positive color counts only.

`disjoint.py` checks the three differences of consecutive lists by exploring the paired families after each bit. The tests visit 32, 40 and 77 paired states. `perturb.py` requires two incorrect modifications of the first list to fail. Removing x = 138 and adding x = 139 were both detected. The second implementation shares the paper's mathematical identities with Lean. It does not independently prove those identities.

## Formal evidence

Use the pinned Lean 4.33.1 toolchain and its standard library. Keep the directories separate because they use some of the same module names. The full local builds use the macOS precompilation option for speed. Review the source before executing local code. The non-optimized path omits the word `macos`.

```sh
(cd threshold && sh build.sh macos)
(cd blocks && sh check.sh macos && sh prefixes.sh)
```

The block check reused the freshly built common modules for the last three targets of `prefixes.sh`. In both directories, replay with `leanchecker` preserves dependencies on compiled evaluation. A replay does not turn these checks into kernel-only proofs.

| Pages | Files and declarations | Scope |
| --- | --- | --- |
| 1, 5–6 | threshold/Classification.lean · classify16, classify32 | The two lower avoidance classes |
| 3–4 | threshold/Decision.lean and Linear.lean · classify, finiteMemory, linear | The fixed-precision test and its first-witness bound |
| 7 | threshold/Maximum.lean · exact137 | Witness at 274 and no multiple of 64. The least index is checked separately by direct calculation. |
| 7 | threshold/Headline.lean · isolated, classify64 | Uniqueness uses the compiled finite check in Audit.lean. |
| 8, 10 | blocks/Stability.lean and Corollaries.lean · tower, firstIndex | The block law under the stated divisibility hypothesis and its first-index consequence |
| 9, 11–12 | blocks/Exact.lean · max6, max7, max8 | The exact layers depend on the compiled checks at 64, 128, 256 and 512. |
| 13 | blocks/Corollaries.lean, Prefixes.lean and Envelope.lean · dichotomy, hitCount_partial, discrepancy | Propagation of avoidance, the prefix count and the error equivalence |

The paper also includes hand arguments, numerical examples and an application of the three-square theorem. This table does not imply that every sentence was mechanized. The checks establish neither publication priority nor peer review.

## Rebuild the paper

The edited LaTeX is self-contained. With the TeX resources available, run `tectonic paper.tex`. The archive records the released PDF’s SHA-256 digest in `source.json`. A fresh TeX build may assign a different creation time.
