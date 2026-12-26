# Separation and prime powers in disjoint blocks with equal least common multiples

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/1202c9a89464ea0ac358c9cff6cd02ddbecec596/solves/consecutive-interval-lcms) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25649700](https://doi.org/10.5281/zenodo.25649700) · [Download the proof ZIP](https://zenodo.org/records/25649700/files/consecutive-interval-lcms.zip?download=1)

Suppose two disjoint blocks of k consecutive positive integers have equal least common multiples. A computational argument gives a distance of at least 17k + 2 between their starts. Every fraction s/t between the smallest and largest cross-block ratios, written in lowest terms with the later number above the earlier one, must have s + t at least 19.

The key step removes the terms that match exactly after scaling. The remaining product retains a factorial bound. Fourteen Lean modules check the arithmetic reduction. Two finite implementations agree. The estimates about primes and the executable computations are external inputs. The general conjecture remains open.

Danesh and Bianchetti developed the prime-power transport method. Wu studied special witnesses, including doubled pairs. Solitude1312 supplied a Farey method used in an earlier bounded check. Julsgaard reports complete arguments at five and six and credits earlier work by MaxwellLaw and k4its1t. Wang reports larger bounded searches. The bounded checks here are included for reproducibility.

[Erdős problem 677](https://www.erdosproblems.com/677) · [Danesh and Bianchetti](https://doi.org/10.14445/22315373/IJMTT-V72I9P101) · [Dickson Wu](https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-29-000011) · [Solitude1312](https://github.com/Solitude1312/open-math-agents/blob/14746001da4bb7e1cb0ea836cab14216a8872676/research/erdos-2026-12-02/677/LCMApproximants.md) · [Thomas Julsgaard](https://aixiv.online/abs/2612.03214) · [Ethan Cheung Wang](https://isitsolved.com/journal/2612.01470/erdos-677-theorem-g-exclusions-to-2176-000-000-k-7-and-220)

## Replay

[SearchTransfer](SearchTransfer.lean) states exactly what the finite search must prove. [NumericTail](NumericTail.lean) lists the explicit bounds from the literature and the finite factorial comparisons. [Cofactors](Cofactors.lean) combines the conclusions. The auxiliary polynomial, continued fraction and exceptional curve computations are separate. The Python programs need only the standard library with Python 3.10 or later. Work in a fresh copy with no directory named `scratch`. The producer creates it and the two verifiers add their receipts there. For a quick comparison pass `2 10000000` to both C++ searches. Omit the arguments to reproduce the full search, which takes longer. Both print the first and excluded last start. The first program then prints total windows. Both print the number of smooth windows, largest smooth start and length, rough windows surviving the gcd test and aligned candidates. Only the first appends its count of LCM comparisons. See [replay.txt](replay.txt) for the exact outputs.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v AlignedRun
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Cofactors
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v EndpointSpan
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v IntervalCount
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v IntervalDefect
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v NumericTail
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PowerAlignment
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ProductStrip
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v RationalExclusion
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ReflectedBlock
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ResidualLayers
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SearchTransfer
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SieveReduction
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SpanBound
python3 -IB radii49.py
c++ -O3 -std=c++17 negative49.cpp -o tests
./tests
c++ -O3 -std=c++17 grid49.cpp -o grid
c++ -O3 -std=c++17 second49.cpp -o second
./grid
./second
python3 -IB heights.py
python3 -IB make_proof.py scratch
python3 -IB verify_transport.py scratch
python3 -IB verify_runge.py scratch
python3 -IB tests49.py scratch
```

## Authorship

Sarvesh Kapre is the author. OpenAI ChatGPT assisted the earlier work. OpenAI Codex developed the strengthened separation argument, wrote the Lean modules and new searches, adapted the certificate checks and drafted the paper. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
