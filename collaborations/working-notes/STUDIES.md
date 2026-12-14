# Ten studies in machine learning and perception

[Original questions](sources/studies/QUESTIONS.md) · [File inventory](INVENTORY.md) · [How to extract a project](README.md#reconstruct-the-files)

Sunidhi Ashtekar developed these studies with AI assistance. Each row gives a result from a working draft and a test that could change its interpretation. Earlier drafts often asked a broader question. The citations, data provenance and failed comparisons in each project explain the change.

For a first pass, extract one project and the shared review. Substitute any directory name from the table for `consensus-audit-depth`.

```sh
python3 -I -B read.py --extract ../study-copy --only studies/consensus-audit-depth --only studies/RESEARCH_REVIEW.md --only studies/journal
```

The shared review describes overlap between studies. Some experiments reuse the same predictions or votes. Count those as shared evidence. The dated journals sometimes describe a proposed experiment or a pause. Treat them as historical records. Review any download, model run or data-use conditions separately.

| Project | Evidence to inspect | Next test |
| --- | --- | --- |
| [Reviewer assignment](catalog/study-consensus-audit-depth.tsv) | On 151 photos, an allocation of 27 out of 755 grading slots can tie the comparison. A strict reversal needs 28. Both outcomes preserve the individual workloads in the two strata. Start with [the formal statements](sources/studies/consensus-audit-depth/formal/reviewer-assignment/Check.lean) and `paper/manuscript.tex`. | Rebuild the inputs from the original releases and test a prospectively chosen comparison on a new panel. |
| [Admission under risk constraints](catalog/study-prompt-switch-audit.tsv) | `paper/reserve-stationarity.tex` derives an advantage of order √n for a time-aware policy over stationary reserve-and-type rules. The proof uses a rational ceiling, next-slot verification and a positive limiting drift coefficient. | Check the uniform first-passage estimate and the vanishing-drift case before generalizing to delayed feedback. |
| [Grounding and detector labels](catalog/study-comparison-cycles.tsv) | `journal/91-open-images-shuffle-decision.md` reports 14 net repairs on 641 photos. The 108-photo opposite-order subset gave two, inside the shuffle interval. | Replicate the matched comparison with another reader. Preserve the candidate locations and shuffle only names within each photo. |
| [Program repair](catalog/study-scope-witness.tsv) | `confirm/arc/cogarc/PUBLIC-GATE-DECISION.md` compares repairs with later generations after a failed visible test. A change of model can change the winner. | Randomize the order of visible tests and hold writer, input budget and output budget fixed. |
| [Memory across cameras](catalog/study-bearing-audit.tsv) | `study/submission-judgment.md` and `models-experiment/README.md` examine how a camera choice can reveal an object's position even when the object is hidden. | Check physical identity blind to the tracker and score predictions before the object reappears. |
| [Acquisition of visual evidence](catalog/study-crop-scan.tsv) | `review/observed-stream-credit.md` reports a controlled timing comparison. In eight captured traces, all 736 completed images fit the original stream credit. | Find a workload where the intervention actually changes delivery. Measure display times and responses together. |
| [Depth and physical reasoning](catalog/study-depth-certificates.tsv) | `review/cad-chair-decision.md` and `paper/robust-motion.tex` show a ranking change when the depth reference switches from any surface within an outline to the named chair's fitted surface. | Obtain independent surface judgments and repeat on unseen scenes with registration perturbations. |
| [Activation patching](catalog/study-region-transplants.tsv) | `paper/spatial-position-tags.tex` distinguishes a change in a measured probe from a change in evidence used to answer. Several mechanisms fit the same observed interventions. | Measure responses to the distinguishing interventions and include disruption controls. |
| [Paired compression and visual matching](catalog/study-paired-compression-audit.tsv) | `review/whole-board-decision.md` records how using actual score regions or proposed regions changes which reader wins. Earlier notes retain the uncompleted compression experiment. | Use independent marks at new venues, measure setup time and evaluate the same images under both policies. |
| [Timing a clearer view](catalog/study-tie-refresh.tsv) | `paper/acquisition-deadlines.tex` and `logs/deadline/viewing-time-decision.md` separate logged observation time from image delivery. Admissible transition delays can reverse the apparent gain. | Randomize delivery time and record both actual receipt and response. |

## Recheck the formal allocation result

The four Lean modules include the finite inputs and assignment witnesses. This check needs Lean 4.36.0 with `leanchecker`. It uses no photographs, model downloads or individual reviewer files. Run from `collaborations/working-notes`.

```sh
cd sources/studies/consensus-audit-depth/formal/reviewer-assignment
build=$(mktemp -d)
export LEAN_PATH="$build"
for module in Assignment Experiment ReleasedInputs Check
do
  lean -DwarningAsError=true -o "$build/$module.olean" "$module.lean" || exit 1
done
leanchecker -v Assignment Experiment ReleasedInputs Check
```

The compiled theorem concerns these integer coefficients and feasible assignments. To trace them to the original ballots and predictions, see the [exporter](sources/studies/consensus-audit-depth/formal/reviewer-assignment/export_inputs.py) and [recorded digests](sources/studies/consensus-audit-depth/formal/reviewer-assignment/README.md). The original `check.sh` also expects a separately reconstructed data bank. The source collection omits that bank, individual ballots, source photographs, model weights, third-party datasets and bulk predictions. Other historical scripts can require omitted inputs, generated figures, project-specific environments or external releases. A referenced file in a historical note may be absent. The [catalogs](INVENTORY.md) specify exactly what is included.
