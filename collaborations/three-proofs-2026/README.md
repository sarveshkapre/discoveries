# Quet’s recurrence, square packings and balanced districts

**Sunidhi Ashtekar and Sarvesh Kapre · Three preprints · 30 December 2026**

| Paper | Pages | Where to start | Source and citation |
|---|---:|---|---|
| [Powers and oscillations in Quet's recurrence](papers/quet-oscillations.pdf) | 20 | Compare the two plots on page 1. The second plot samples just the left endpoints of the arcs in the first. The change of scale explains how small errors can add up. | [TeX](papers/quet-oscillations.tex) · [BibTeX](papers/quet-oscillations.bib) |
| [When five squares decide a packing](papers/square-lists.pdf) | 13 | Start with the 22 squares on page 1. The ordinary shelf arrangement runs out of height. A quarter turn after the first shelf makes the same list fit. | [TeX](papers/square-lists.tex) · [BibTeX](papers/square-lists.bib) |
| [The cost of winning balanced districts](papers/balanced-districts.pdf) | 10 | With 342 voters a party can win with 95 votes in either 36 or 37 districts. Add one voter. The cost stays at 95, but the even option disappears for good. | [TeX](papers/balanced-districts.tex) · [BibTeX](papers/balanced-districts.bib) |

[What was known](PRECEDENCE.md) compares each paper with the closest work we found. [The proof map](MAP.md) gives the hypotheses and points to the Lean statements. All three papers share one pinned Lean project. [The source record](logs/sources.txt) distinguishes the four earlier [Discoveries proofs](https://github.com/sarveshkapre/discoveries/tree/872aa890079484a506c0b3960df2824ed872d70f) from their extensions.

Sarvesh Kapre directed this research. OpenAI Codex developed the arguments, formal proofs and calculations, prepared the figures and drafted the papers. Both authors approved these editions. The author review and the Lean checks are separate from independent peer review.

The manuscripts, their TeX sources, figures and accompanying text are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code in this directory is licensed under [Apache 2.0](LICENSE-code). The linked third-party work and dependencies retain their own terms.

## What was checked

* Lean 4.33.1 compiled all 54 core modules into a new output directory with warnings treated as errors. The [core transcript](logs/proof-replay.txt) contains the statements, axiom dependencies, fresh replay of the entire import closure of `Audit` and a separate replay of each module.
* Two readers import the project. [Downstream](checks/Downstream.lean) restates the original recurrence and tests the conclusions on all three problems. [AlmostSquares](checks/AlmostSquares.lean) proves the two directions of the election comparison. Its import closure also received a fresh replay. The 95 core and 10 additional declarations audited by name use only `propext`, `Classical.choice` and `Quot.sound` or subsets of these. See the [log audit](logs/validation.txt).
* Separate calculations reproduce [25,912 OEIS entries](logs/tables.txt), match the [31 exact outputs](logs/crosscheck.txt) from the Lean executables, and reconcile the [typeset tables](logs/printed.txt). Rebuilding the figures and the three PDFs in a separate directory gave byte-identical files on the authors’ build machine.
* Lean checks the formal mathematics. The paper's bit-complexity argument, timing of an implementation, numerical integrations and historical priority require separate assessment. This record contains no peer-review decision.

## How to reproduce the proofs

Run from the directory containing this file. The archive omits build products, toolchains and third-party packages. Verify the file inventory first. On Linux, `sha256sum -c SHA256SUMS` is equivalent to the first command.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
python3 -B checks/replay_log.py
```

The Python command checks the **archived transcripts** against the sources. To recheck the mathematics, use the following commands in a clean checkout with Elan installed. Review the dependency pins in [lake-manifest.json](proofs/lake-manifest.json) before fetching packages. The cache step requires network access on a new machine. Skip it if the pinned Lake environment is already available.

```sh
set -eu
cd proofs
lake exe cache get
export PAPERS_OUT="$PWD/.lake/replay"
lake env sh reproduce.sh > "$PWD/proof-replay.txt" 2>&1
lake env sh ../checks/clients.sh
python3 -B ../checks/replay_log.py "$PWD/proof-replay.txt" "$PAPERS_OUT/clients"
cd ..
python3 -B checks/crosscheck.py "$PAPERS_OUT/clients/lean-access.txt" "$PAPERS_OUT/clients/lean-votes.txt"
```

Use an empty `PAPERS_OUT` for a new build. A fresh kernel replay can be silent for several minutes. The two scripts stop on errors. The client script also compares the executable outputs against the distributed logs. This edition was checked offline on Apple silicon using the installed Lean toolchain and the locally cached Mathlib build at `0df444a360eaa60ab8c11dca51a86af692955474`. Downloading the packages on a new machine was not tested.

## How to reproduce the calculations

Run the following in the package root with Python 3.10 or later and assertions enabled. The mathematical checks use the standard library. The final command also uses Poppler's `pdftotext`, `pdffonts` and `pdfinfo`.

```sh
set -eu
for script in tables identities elections squares quet_integers modular quet_waves cutoff window crosscheck
do
  python3 -B "checks/$script.py"
done
python3 -B checks/printed.py
```

[Tables](checks/tables.py) regenerates the sequences and compares normalized hashes without a network connection. It accepts a directory containing four plain-text OEIS tables as an optional argument for a direct comparison. The source links are in [MAP.md](MAP.md). The log and figure checks use the archived numerical outputs. To compute an individual value of Quet's recurrence, run `python3 -B checks/jumps.py 95 10^12`. Here `10^12` is an input convention of the script.

## How to rebuild the papers

The three LaTeX files need only the five included figure PDFs. For a full rebuild, work in a copy, use ReportLab 4.4.10 with its Vera fonts and Tectonic 0.17.0 with the required TeX bundle cached. The figure step replaces the figure PDFs in that copy.

```sh
set -eu
for script in plot_elections plot_squares plot_quet
do
  python3 -B "checks/$script.py"
done
cd papers
export SOURCE_DATE_EPOCH=1798588800
for paper in balanced-districts square-lists quet-oscillations
do
  tectonic --only-cached --untrusted "$paper.tex"
done
cd ..
python3 -B checks/printed.py
```

Other TeX bundles or fonts may give different page breaks or hashes. The printed-value checks target the page breaks of the distributed edition.
