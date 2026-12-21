# Merged Lean submissions

This directory preserves the Lean files changed in the final submitted revision of each of the merged pull requests in the catalog. Each file was retrieved from the public pull-request head and checked against its Git blob ID. The [submission index](../catalog/submissions.md) connects each PR to its contribution record, including review and priority notes.

| Collection | Archived files | Scope |
| --- | ---: | --- |
| [Left to Solve](left-to-solve/) | 57 | 25 proof files, 26 statement files and 6 partial reductions. Some formal statements still await alignment review. |
| [P=NP](small-circuits/) | 30 | Lean files for the individual posted proof obligations. The model and constants vary by problem. |

The [source manifest](../data/community-files.json) identifies the repository, PR number, head commit, original path and exact blob for every copy. These are individual submissions. Replaying a file can require the original repository environment and its matching version of Lean. The proofs in the [featured packages](../solves/) have separate verification reports.

The directory for each project contains its historical license and notice files, keyed by Git blob ID. Forty-three early Left to Solve revisions predate the license file in that repository. Their files are preserved here as the contributor’s public submissions. The manifest identifies which notices were present at each revision.
