# Source inventory

[How to extract files](README.md#reconstruct-the-files) · [Question index](QUESTIONS.md) · [Study guide](STUDIES.md)

The tab-separated catalogs list the complete extraction paths. Each row records byte size and SHA-256. Lean files also have a Git blob ID. The location column selects a file in `sources/`, a ZIP member, or an identical file in the contributed snapshot. An edited copy has contact details, administrative references or local paths removed. The generated ledger is a selection of fields from the original logs.

| Collection and file list | Paths | Lean | Direct files | Reused from snapshot | Packed |
| --- | ---: | ---: | ---: | ---: | ---: |
| [boolean-models](catalog/boolean-models.tsv) | 3 | 0 | 3 | 0 | 0 |
| [circuits](catalog/circuits.tsv) | 6,326 | 1,070 | 0 | 78 | 6,248 |
| [compression](catalog/compression.tsv) | 3 | 0 | 3 | 0 | 0 |
| [december](catalog/december.tsv) | 127 | 60 | 36 | 14 | 77 |
| [ledger](catalog/ledger.tsv) | 5 | 0 | 5 | 0 | 0 |
| [manuscript-sources](catalog/manuscript-sources.tsv) | 277 | 7 | 0 | 91 | 186 |
| [mathematics-a-f](catalog/mathematics-a-f.tsv) | 552 | 229 | 0 | 85 | 467 |
| [mathematics-g-p](catalog/mathematics-g-p.tsv) | 737 | 285 | 8 | 115 | 614 |
| [mathematics-q-z](catalog/mathematics-q-z.tsv) | 1,003 | 457 | 29 | 114 | 860 |
| [primitive-roots](catalog/primitive-roots.tsv) | 1,503 | 1,375 | 2 | 21 | 1,480 |
| [scratch](catalog/scratch.tsv) | 748 | 513 | 0 | 12 | 736 |
| [studies-common](catalog/studies-common.tsv) | 11 | 0 | 1 | 0 | 10 |
| [study-bearing-audit](catalog/study-bearing-audit.tsv) | 2,197 | 0 | 0 | 0 | 2,197 |
| [study-comparison-cycles](catalog/study-comparison-cycles.tsv) | 690 | 0 | 0 | 0 | 690 |
| [study-consensus-audit-depth](catalog/study-consensus-audit-depth.tsv) | 186 | 4 | 8 | 0 | 178 |
| [study-crop-scan](catalog/study-crop-scan.tsv) | 456 | 0 | 0 | 0 | 456 |
| [study-depth-certificates](catalog/study-depth-certificates.tsv) | 440 | 0 | 0 | 0 | 440 |
| [study-paired-compression-audit](catalog/study-paired-compression-audit.tsv) | 330 | 0 | 0 | 1 | 329 |
| [study-prompt-switch-audit](catalog/study-prompt-switch-audit.tsv) | 282 | 0 | 0 | 0 | 282 |
| [study-region-transplants](catalog/study-region-transplants.tsv) | 252 | 0 | 0 | 0 | 252 |
| [study-scope-witness](catalog/study-scope-witness.tsv) | 287 | 0 | 0 | 0 | 287 |
| [study-tie-refresh](catalog/study-tie-refresh.tsv) | 100 | 0 | 0 | 0 | 100 |
| [worktrees](catalog/worktrees.tsv) | 840 | 408 | 3 | 137 | 700 |
| **Total** | 17,355 | 4,408 | 98 | 668 | 16,589 |

Counts are paths, including versions, scaffolds and alternative proofs. Multiple copies of one result can appear across the collections.

## Mathematics directory

Use `--only research/<directory>` with the reader. For a problem number, begin in the [question index](QUESTIONS.md).

| Path under `research/` | Files | First note or source | File list |
| --- | ---: | --- | --- |
| `AlonTarsiBalancedCoefficient.lean` | 1 | `AlonTarsiBalancedCoefficient.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `DelacorteCertificate.lean` | 1 | `DelacorteCertificate.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `LevelEleven.lean` | 1 | `LevelEleven.lean` | [paths](catalog/mathematics-g-p.tsv) |
| `PlanarPerfect.lean` | 1 | `PlanarPerfect.lean` | [paths](catalog/mathematics-g-p.tsv) |
| `TranslationInvariant.lean` | 1 | `TranslationInvariant.lean` | [paths](catalog/mathematics-q-z.tsv) |
| `abundancy-1024-513` | 8 | `notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `achilles-radical` | 5 | `Results.md` | [paths](catalog/mathematics-a-f.tsv) |
| `admissible-prime-tuples` | 1 | `TwinPrimeConsequence.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `affine-sylow-character` | 9 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `almost-repdigit-primes` | 4 | `cover.py` | [paths](catalog/mathematics-a-f.tsv) |
| `alon-tarsi-orientations.md` | 1 | `alon-tarsi-orientations.md` | [paths](catalog/mathematics-a-f.tsv) |
| `alon-tarsi-prime-power.md` | 1 | `alon-tarsi-prime-power.md` | [paths](catalog/mathematics-a-f.tsv) |
| `alon_tarsi_interpolation.cpp` | 1 | `alon_tarsi_interpolation.cpp` | [paths](catalog/mathematics-a-f.tsv) |
| `alternating-divisor-returns` | 4 | `walk.py` | [paths](catalog/mathematics-a-f.tsv) |
| `alternating-gcd` | 5 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `alternating-multiples-sieve` | 4 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `analytic-spread-quotient` | 2 | `verdict.json` | [paths](catalog/mathematics-a-f.tsv) |
| `annulus-exit-time` | 4 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `arithmetic-derivative-fixed-points` | 4 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `arithmetic-derivative-path` | 3 | `obstructions.md` | [paths](catalog/mathematics-a-f.tsv) |
| `arithmetic-tuples` | 10 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `asymmetric-triple-regular` | 14 | `screen.py` | [paths](catalog/mathematics-a-f.tsv) |
| `bacher-euclid-game` | 11 | `wide.cpp` | [paths](catalog/mathematics-a-f.tsv) |
| `ball-packing-shell` | 3 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `base-five-square-denominators` | 9 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `bicirculant-hamiltonicity` | 12 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `binary-carryless-divisors` | 5 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `binary-spiral` | 2 | `replay.py` | [paths](catalog/mathematics-a-f.tsv) |
| `binomial-sum-multiplicity` | 2 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `boolean-lattice-factors` | 9 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `brennan-prime-products` | 6 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `caccetta-haggkvist` | 2 | `matrix-H2-verdict.json` | [paths](catalog/mathematics-a-f.tsv) |
| `cantor-intersection` | 6 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `catalan-divisor-count` | 4 | `CarryParity.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `cats-tongue-powers` | 11 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `cestnik-nested-recurrence` | 5 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `chebyshev-primality` | 13 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `circuit-complexity` | 54 | `README.md` | [paths](catalog/circuits.tsv) |
| `class-transpositions` | 14 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `cofibrant-topological-spaces` | 7 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `cographic-fiber-counts` | 1 | `search.py` | [paths](catalog/mathematics-a-f.tsv) |
| `compact-intersections` | 1 | `UltrafilterLimits.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `comparable-prime-supports` | 5 | `Results.md` | [paths](catalog/mathematics-a-f.tsv) |
| `complete-pivoting-five` | 16 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `consecutive-product-sums` | 10 | `interval.md` | [paths](catalog/mathematics-a-f.tsv) |
| `consecutive-square-packing` | 9 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `coprime-hexagonal-spiral` | 4 | `oeis-a397826.R2.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `cousin-prime-records` | 3 | `RecordSize.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `critical-tensor-product` | 6 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `cube-saturation` | 7 | `notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `cubic-successor` | 8 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `cubic-sum-powers-of-two` | 4 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `dedekind-sum-congruence` | 2 | `checker-verdict.json` | [paths](catalog/mathematics-a-f.tsv) |
| `deficiency-six` | 14 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `degenerate-wave` | 6 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `del-pezzo-square-four` | 1 | `mo-425858.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `delacorte` | 4 | `notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `deterministic-shifts` | 3 | `Proof.md` | [paths](catalog/mathematics-a-f.tsv) |
| `devils-sequence` | 4 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `diagonal-pawn-walk` | 2 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `digit-one-minimum` | 9 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `digit-power-iteration` | 5 | `oeis-a175402.R2.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `disjoint-power-digits` | 6 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `divisor-ideal-sperner` | 5 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `divisor-multiplicity-walk` | 17 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `divisor-prefix-products` | 1 | `ValuationLayers.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `divisor-sum-commutation` | 7 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `domino-paths` | 3 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `double-delete` | 4 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `dual-riesel` | 2 | `search.cpp` | [paths](catalog/mathematics-a-f.tsv) |
| `dvr-counting` | 6 | `Proof.md` | [paths](catalog/mathematics-a-f.tsv) |
| `e8-frame-obstruction` | 4 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `egyptian-fraction-extrema` | 1 | `oeis-a257843.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `ekg-fixed-points` | 6 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `entangled-quadratic-forms` | 7 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `etale-local-acyclicity` | 3 | `verdict.json` | [paths](catalog/mathematics-a-f.tsv) |
| `exponential-comma` | 4 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `factorial-square-cube-sixth` | 3 | `Results.md` | [paths](catalog/mathematics-a-f.tsv) |
| `fake-laver-density` | 9 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `ferrers` | 3 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `fibonacci-lcm-residues` | 2 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `finite-map-chains` | 10 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `flat-ternary` | 8 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `floor-division-orbits` | 4 | `orbit.py` | [paths](catalog/mathematics-a-f.tsv) |
| `four-base-palindromes` | 75 | `affine-asymptotic-obstruction.md` | [paths](catalog/mathematics-a-f.tsv) |
| `four-cube-representations` | 7 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `four-divisor-records` | 6 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `fourth-moment-slice` | 8 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `fractional-coloring-degree-four` | 7 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `frobenius-curve` | 2 | `Reduction.lean` | [paths](catalog/mathematics-a-f.tsv) |
| `frobenius-prime-counts` | 5 | `Notes.md` | [paths](catalog/mathematics-a-f.tsv) |
| `gao-linfty` | 1 | `StoneanLift.lean` | [paths](catalog/mathematics-g-p.tsv) |
| `gcd-affine-recurrence` | 4 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `gcd-countdown` | 6 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `generalized-collatz-cycles` | 4 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `girth-six` | 3 | `notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `golden-ratio-prime-generator` | 12 | `Proof.md` | [paths](catalog/mathematics-g-p.tsv) |
| `granville-prime-congruence` | 4 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `granville-selfridge` | 4 | `verify.py` | [paths](catalog/mathematics-g-p.tsv) |
| `great-circle-coloring` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `greedy-coprime-differences` | 9 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `greedy-coprime-windows` | 8 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `greedy-distinct-remainders` | 3 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `greedy-divisor-sums` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `greedy-sum-array` | 3 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `grid-bandwidth` | 3 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `guy-divisor-sum` | 8 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `hausdorff-basis` | 3 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `hexagon-deposits` | 1 | `sylow.tex` | [paths](catalog/manuscript-sources.tsv) |
| `hexagonal-spiral` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `hofstadter-3-6` | 2 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `induced-edge-coloring` | 2 | `mo-330734.R3.lean` | [paths](catalog/mathematics-g-p.tsv) |
| `inverse-totient-parity` | 10 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `inversion-sequences` | 31 | `REPLAY.md` | [paths](catalog/mathematics-g-p.tsv) |
| `irreducible-rectangles` | 8 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `iterated-harmonic-numbers` | 3 | `IncrementSymmetry.lean` | [paths](catalog/mathematics-g-p.tsv) |
| `jagy-ternary-forms` | 4 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `johnson-genus` | 11 | `Euler.lean` | [paths](catalog/mathematics-g-p.tsv) |
| `kimberling-rule-one` | 8 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `knight-growth` | 9 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `krawtchouk-permanent` | 7 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `latin-polygon-fillings` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `lattice-walk-reconstruction` | 6 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `laver-sparse-rows` | 10 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `line-digraph-width` | 4 | `Height.md` | [paths](catalog/mathematics-g-p.tsv) |
| `log-phase-exponential-sum` | 3 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `logarithmic-darboux-crossing` | 2 | `verdict.json` | [paths](catalog/mathematics-g-p.tsv) |
| `longest-path-incidence` | 5 | `SingleDefect.md` | [paths](catalog/mathematics-g-p.tsv) |
| `lori-expulsion` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `lts-manuscripts` | 276 | `mo-86476.md` | [paths](catalog/manuscript-sources.tsv) |
| `lucas-collatz` | 3 | `search.cpp` | [paths](catalog/mathematics-g-p.tsv) |
| `lustig-complexes` | 3 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `markoff-additive-representations` | 3 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `matching-base-suffixes` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `maximal-base-digit` | 6 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `minimum-prime-toeplitz` | 14 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `mixed-power-identity` | 13 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `moment-rank-heredity` | 10 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `monotone-four` | 7 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `monsky-polynomial-span` | 10 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `multipartite-genus` | 7 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `multiply-perfect-preimages` | 9 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `near-repdigit-primes` | 10 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `nested-prime-power-totients` | 8 | `README.md` | [paths](catalog/mathematics-g-p.tsv) |
| `nine-digit-prime` | 12 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `oblong-records` | 6 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `oblong-square-tilings` | 27 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `odd-abundant-half` | 6 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `odd-dirichlet-collisions` | 6 | `affine_search.py` | [paths](catalog/mathematics-g-p.tsv) |
| `odd-perfect-power-gaps` | 2 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `oliveri-recurrence` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `one-cusped-coxeter` | 10 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `operator-linearization` | 2 | `mo-249489.lean` | [paths](catalog/mathematics-g-p.tsv) |
| `orlicz-modular-bound` | 2 | `mo-253990.lean` | [paths](catalog/mathematics-g-p.tsv) |
| `orthant-moment-measures` | 2 | `mo-86970.lean` | [paths](catalog/mathematics-g-p.tsv) |
| `palindrome-decompositions` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `pandigital-partners` | 35 | `README.md` | [paths](catalog/mathematics-g-p.tsv) |
| `partition-polynomial-turan` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `pascal-fibonacci-sparsity` | 12 | `Results.md` | [paths](catalog/mathematics-g-p.tsv) |
| `polynomial-two-cycle` | 2 | `mo-266783.lean` | [paths](catalog/mathematics-g-p.tsv) |
| `portfolio-2026-12` | 127 | `totient/README.md` | [paths](catalog/december.tsv) |
| `power-two-square-partitions` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `powerback-exponents` | 8 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `powerful-smooth-minima` | 10 | `first-occurrences.md` | [paths](catalog/mathematics-g-p.tsv) |
| `practical-halves-representation` | 7 | `README.md` | [paths](catalog/mathematics-g-p.tsv) |
| `practical-pentagonal` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-chain-divisor-iteration` | 9 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-difference-gaps` | 3 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-digit-fours` | 4 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-factor-recursion` | 4 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-gap-rearrangement` | 2 | `verdict.json` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-partition-types` | 11 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-pattern-windows` | 6 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-plus-powers` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-plus-weighted-powers-of-two` | 8 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-prefix-power-sums` | 8 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-pyramid-limit` | 4 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-quadratic-ratio` | 6 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-square-avoidance` | 10 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-square-patterns` | 7 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-stopping-times` | 65 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-subtraction-game` | 2 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-subtraction-records` | 3 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-toeplitz-permanent` | 5 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `prime-tour` | 10 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `primitive-root-sums` | 1503 | `Argument.md` | [paths](catalog/primitive-roots.tsv) |
| `primitive-root-triangle-products` | 9 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `primitive-root-triangles` | 8 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `primitive-weird-cubes` | 4 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `primorial-counterexample` | 11 | `search.cpp` | [paths](catalog/mathematics-g-p.tsv) |
| `primorial-derivative-disjointness` | 8 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `primorial-gaps` | 6 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `progression-palindromes` | 6 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `pythagorean-greedy-chain` | 4 | `Notes.md` | [paths](catalog/mathematics-g-p.tsv) |
| `quadratic-prime-windows` | 7 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `quartic-square-cube` | 2 | `polynomial-obstruction.txt` | [paths](catalog/mathematics-q-z.tsv) |
| `radical-divisor-sum` | 5 | `notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `rational-critical-points` | 8 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `reciprocal-square-counts` | 113 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `reflected-difference-weights` | 5 | `ConjugateStrip.lean` | [paths](catalog/mathematics-q-z.tsv) |
| `regular-sphere-contacts` | 16 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `repdigit-prime-pairs` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `repeating-decimal-balance` | 11 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `repunit-records` | 99 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `reset-sequence` | 4 | `simulate.py` | [paths](catalog/mathematics-q-z.tsv) |
| `restricted-decimal-cubes` | 15 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `restricted-digit-squares` | 5 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `reverse-add-thirteen` | 7 | `Prefix.md` | [paths](catalog/mathematics-q-z.tsv) |
| `reverse-and-add` | 8 | `search.py` | [paths](catalog/mathematics-q-z.tsv) |
| `rigid-involution-triples` | 7 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `ripa-powers` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `rising-factorial-digits` | 7 | `Results.md` | [paths](catalog/mathematics-q-z.tsv) |
| `rkhs-covering-number` | 2 | `mo-385762.lean` | [paths](catalog/mathematics-q-z.tsv) |
| `rough-divisor-sum` | 7 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `rule-137-axis` | 3 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `savage-go` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `segre-chern-binomial` | 2 | `checker-verdict.json` | [paths](catalog/mathematics-q-z.tsv) |
| `self-avoiding-walk-languages` | 2 | `Countability.lean` | [paths](catalog/mathematics-q-z.tsv) |
| `semiprime-circles` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `seven-leading-palindromic-cubes` | 5 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `shannon-larger-term` | 3 | `Results.md` | [paths](catalog/mathematics-q-z.tsv) |
| `shifted-pascal` | 4 | `mo-515444.R1.H2.R1.lean` | [paths](catalog/mathematics-q-z.tsv) |
| `sierpinski-egyptian-fractions` | 2 | `mod13-verdict.json` | [paths](catalog/mathematics-q-z.tsv) |
| `sigma-polynomial` | 9 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `sigma-prime-support` | 8 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `signed-cube-partitions` | 9 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `signed-fourth-power-partitions` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `signed-matrix-recovery` | 4 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `signed-prime-power-partitions` | 12 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `sigrist-or` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `simultaneous-xor-squares` | 4 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `single-stone-hex` | 4 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `six-prime-factor-run` | 2 | `PowerNeighbors.lean` | [paths](catalog/mathematics-q-z.tsv) |
| `six-prime-ranks` | 5 | `proof.md` | [paths](catalog/mathematics-q-z.tsv) |
| `six-square-inputs` | 7 | `README.md` | [paths](catalog/mathematics-q-z.tsv) |
| `smooth-rank-records` | 4 | `six-prime-bound.md` | [paths](catalog/mathematics-q-z.tsv) |
| `somos-integrality` | 5 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `sopfr-fixed-points` | 3 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `sphere-covering-32` | 8 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `sphere-triangulation` | 2 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `square-additive-midpoints` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `square-digit-grids` | 4 | `SlidingSquares.md` | [paths](catalog/mathematics-q-z.tsv) |
| `square-diophantine-triples` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `square-discriminant` | 11 | `notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `square-divisor-chain` | 8 | `notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `square-linear-four-squares` | 61 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `square-progression-gaps` | 12 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `square-sum-free-tuples` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `square-totient-prime-sums` | 4 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `steenrod-generating-identities` | 2 | `mo-180636.lean` | [paths](catalog/mathematics-q-z.tsv) |
| `strict-knapsack-parity` | 3 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `strict-slope-drawings` | 5 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `subsequential-k-network` | 3 | `notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `sum-product-dialogue` | 12 | `ObservationGraph.md` | [paths](catalog/mathematics-q-z.tsv) |
| `sun-coprime-permutations` | 64 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `symmetric-divisor-cycles` | 7 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `symmetric-zarankiewicz` | 4 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `tangential-odd-spheres` | 39 | `README.md` | [paths](catalog/mathematics-q-z.tsv) |
| `tensor-multiplication-kernel` | 2 | `mo-312486.lean` | [paths](catalog/mathematics-q-z.tsv) |
| `ternary-carryless-divisors` | 8 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `three-clique-layers` | 7 | `Results.md` | [paths](catalog/mathematics-q-z.tsv) |
| `three-digit-cubes` | 8 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `three-square-records` | 3 | `verdict.json` | [paths](catalog/mathematics-q-z.tsv) |
| `toeplitz-band-minimum` | 12 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `toeplitz-cycle-distance` | 12 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `toeplitz-permanent-collisions` | 10 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `totient-divisor-powers` | 10 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `totient-neighbour` | 4 | `EvenPowers.md` | [paths](catalog/mathematics-q-z.tsv) |
| `totient-product-sums` | 7 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `totient-recurrence` | 3 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `totient-square-witnesses` | 29 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `triangle-free-rank` | 7 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `triangular-add-orbits` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `triangular-digit-difference` | 3 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `triangular-inverse-sums` | 9 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `triangular-primitive-triples` | 5 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `two-adic-symmetric-sums` | 7 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `two-exception-square-digits` | 10 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `two-interior-crossings` | 14 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `two-regular-spectral-limit` | 38 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `unimodular-fiber-counts` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `union-closed-threshold` | 11 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `unrestricted-partition-signs` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `vandermonde-paths` | 5 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `visibility-skyline` | 8 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `wang-hamming-balls` | 3 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `weighted-bernoulli-entropy` | 10 | `Relations.md` | [paths](catalog/mathematics-q-z.tsv) |
| `weighted-four-square` | 4 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `xor-neighbor-squares` | 6 | `Notes.md` | [paths](catalog/mathematics-q-z.tsv) |
| `xor-zero` | 1 | `LocalObstruction.lean` | [paths](catalog/mathematics-q-z.tsv) |
