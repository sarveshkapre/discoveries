# Verification and publication standard

A reader should be able to identify the exact question, find the proof and tell who established each part of the result.

## Recording a result

1. Start with a dated public source for the original question. Record its author, numbering, hypotheses, quantifiers and any corrections to the statement.
2. Give the precise conclusion and its limits. Credit previous proofs, constructions, computational witnesses and independent checks. Describe the human and AI contributions when there is a public disclosure.
3. Add or update the stable claim ID in [data/records.json](data/records.json). For work indexed in [open submissions](data/open-submissions.json), move the entry with its original ID into the main file when review concludes. Never keep an ID in both files. Link every relevant PR to that claim. Split distinct claims from one paper and keep alternate submissions of the same claim together. When consolidating duplicate records, keep the older ID and list the other IDs in its `aliases` array so existing links reach the combined evidence.
4. Record review, publication and priority separately. Cite the actual version of the manuscript, the formal theorem names, upstream revision and public review. A checked Lean statement still needs comparison with the source question.
5. For a proof package, add a directory in `solves/` containing a README, `source.json`, the redistributable evidence, its license notices and replay instructions. Pin source commits. Record the paper edition and SHA-256. Describe exactly which computations or Lean targets were run and their limitations.
6. Regenerate the indexes with `python3 scripts/catalog.py --write`. Review every artifact change before updating `data/artifacts.sha256`. Run `python3 scripts/verify.py` before publication. Corrections to a statement or attribution should identify the superseded evidence in the record.

## Reviewing priority

Maintain one comparison per problem in [the review data](data/priority-review.json). Record the exact claim, dated sources, search terms and the part of the result each source covers. Check earlier special cases, equivalent statements, archived versions and direct implications. Keep unresolved comparisons out of the count. A search that finds no earlier match leaves historical priority unproven.

Regenerate the catalog first, then run `python3 scripts/portfolio.py --site PATH_TO_SITE --write` with a local copy of the portfolio. This keeps the README, [literature review](PRIORITY.md), report and site data together. Check the result with `python3 scripts/verify.py` and `python3 scripts/portfolio.py --site PATH_TO_SITE`. Run the site’s tests before release.

## Interpreting the evidence

| Evidence | What it establishes |
| --- | --- |
| Counterexample | A witness satisfying the hypotheses and contradicting the conclusion. A better global extremum requires its own argument. |
| Formal proof | The named declaration holds under the formal hypotheses and the reported axioms. Check statement alignment and dependencies. |
| Computer-assisted result | A specified algorithm or certificate covers the stated cases. Record any mathematical reduction and the completeness argument. |
| Merged PR | Upstream accepted a change. Its role can be a statement, lemma, formalization, mathematical result or correction. |
| Registry entry | A versioned set of named formal statements has a public verification record. |
| Manuscript | A dated exposition exists. Preprint, journal submission, acceptance and publication each require their own source. |
| Open submission | A public argument awaits the stated review. Its proposed conclusion stays attributed to the submission. |

Use “original” only with a source-specific priority review. Keep known results, replications, formalizations, partial bounds, withdrawn attempts and literature corrections visible under their own descriptions. A stronger theorem, revised paper or another proof can enrich one claim without increasing the number of solved problems.

## Lean evidence

For a new Lean source, record the stable claim ID, public source revision, file path and Git blob ID. Reuse an existing byte-identical copy where possible. Put evidence for an open or closed pull request under its recorded review state. Preserve the license and notices that apply at the source revision, or link the artifact upstream when its reuse terms are unclear. The [Lean index](catalog/lean.md) covers both archived and upstream-only sources.

## Reuse

Preserve the upstream notices included with code. Paper licenses follow the cited editions. Independently authored third-party papers, dependencies and community infrastructure remain at their original sources unless redistribution terms have been established. Link a public source when rights or provenance are unclear.

## Keeping the report and website aligned

The core claims in `data/records.json`, [public submissions awaiting review](data/open-submissions.json) and the PR states in `data/submissions.json` drive the catalog and report. Preserve precise scope, negative results and author credit. The [joint manuscript index](collaborations/manuscripts.md) is a separate bibliography. The same theorem may occur in several places. Count each work in its own collection only.

1. Refresh GitHub and Palomar metadata in a current website checkout with `npm run sync:contributions`. Compare the three upstream repositories against the register, including closed PRs. Review public paper editions, the joint index, and [pending archive proposals](https://github.com/sarveshkapre/discoveries/pulls). Keep new claims, revised attribution and unclear corrections for human review.
2. Update reviewed records, PR states, evidence manifests, README highlights, pending links, thumbnails and the discovery stages together. Preserve upstream blob IDs, copyright notices, prior work and edition hashes. Set the dates in `upstream.json` to the actual check dates.
3. Run `python3 -IB scripts/catalog.py --write`, then `python3 -IB scripts/portfolio.py --site "$SITE" --write` with SITE pointing to the website checkout. The latter checks PR states and paper bytes, preserves website links, and renders the joint bibliography and portable HTML report. Run it again without `--write` to check parity. Run `python3 -IB scripts/verify.py` and the website release suite. The archive workflow also checks the generated report on push.
4. Check both published copies of the report and the live catalog, PR register and papers after release. If the two publication steps diverge, record the exact versions and resume the missing step. Never promote a conjecture based solely on a PR merge.

## alphaXiv editions

For a public AI Track preprint, compare the title, byline and manuscript against the archived edition. Add its public abstract URL and the uploaded PDF's SHA-256 to `data/alphaxiv.json` under the paper slug. Omit private uploads and pending submissions. Run `python3 scripts/portfolio.py --site PATH_TO_SITE --write` and repeat without `--write` to check the gallery, report and website. Preserve the original study ID, date, attribution and review status. A mirror adds no discovery or peer-review credit.

For a gallery preprint deposited on Zenodo, verify the title and file hash against the deposited edition. Use the version DOI in the paper manifest (paper.doi), its BibTeX citation and the catalog links (label “Zenodo preprint”). Keep the software index for code. Set paper.alphaxiv to the same public URL as the edition index when recording a new mirror.

For a standalone Zenodo paper outside `solves/`, include its exact `title` and `preprint_doi` alongside the URL and digest. The site check compares the citation and PDF with the manuscript page. Keep software DOIs separate.

For joint papers, confirm the authors’ agreement and preserve byline order. Use a distinct `joint-` key and record the exact PDF URL from the joint bibliography in `source`. Verify externally hosted PDFs against the versioned source before adding their digest. The generator publishes the links in [the edition index](ALPHAXIV.md), the joint bibliography on the site and the report.
