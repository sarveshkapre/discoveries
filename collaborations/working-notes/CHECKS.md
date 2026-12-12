# Checks on the December 12 handoff

These checks test transfer integrity and selected results. They leave the general mathematical arguments, paper readiness and independent replication open for review.

## Archive and extraction

From the repository root, verify the two catalogs and the original snapshot tree. The tree must equal `479c28b3a0a5c5d52e269e268f0e6d8decace6f6`, the root tree of [the contributed revision](https://github.com/sunidhiashtekar/discoveries/tree/5fccd178dbe562388e1a4225f2014569bbee7d80).

```sh
git rev-parse HEAD:collaborations/sunidhiashtekar
python3 -I -B scripts/verify.py
python3 -I -B collaborations/sunidhiashtekar/scripts/verify.py
cd collaborations/working-notes
python3 -I -B read.py --extract ../research-copy
python3 -I -B check_evidence.py ../research-copy
```

The handoff check compared the snapshot with all 1,493 tracked source files by Git tree identity. The two verifiers passed. The reader checked the [file digests](SHA256SUMS), reconstructed the collection in a new directory and checked the individual file hashes and Lean blob IDs. The A260947 check matched the [statement](https://github.com/lefttosolve2/open-math-agents/blob/d99be8a3b5ab3290c57997f6f5548c7e7b83211e/statements/oeis-a260947.lean), 14 source files, their prerequisites and saved acceptance receipts. This is a check of the saved evidence. It does not invoke the external project checker.

## Two additional verification records

* The [Class 110 comparison](sources/research/portfolio-2026-12/audit/class110-comparison.json) preserves selected fields and the SHA-256 of the full Palomar report. Its challenge, solution and comparator hashes match the extracted Class 110 project. The [public workflow](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49008910745) finished successfully. The report records acceptance by con-ron and nanoda for the three named declarations. The later translation algorithm is outside that comparison.
* The [standalone totient replay](sources/research/portfolio-2026-12/audit/totient-lean.log) checks 37 ranges covering all 2,325 cofactors and the combined theorem for the repeated-prime case. An overlapping pilot file also passed and is independent of the combined proof. The saved proof concerns bounded witnesses divisible by the square of a prime above 10,000. The remaining cases use a separate computation.

## Selected replays

Run from the extracted directory, keeping Python assertions enabled.

```sh
python3 -B research/portfolio-2026-12/divisors/verify.py
python3 -B research/totient-square-witnesses/verify.py
python3 -B research/inversion-sequences/check_class129.py 40
python3 -B research/portfolio-2026-12/constructive/bijection.py
python3 -B research/portfolio-2026-12/formal/sylow-public/sylow/verify.py
```

* The divisor verifier found common sum 3528 for the five fixed multipliers and checked two example groups. Its trial divisions leave the analytic lower bound to the written proof.
* The stored totient witness tables passed trial division. The [quick driver](sources/research/portfolio-2026-12/totient/reproduce.py) also passed the explicit large witness, prime obstruction, integer ranges and controls at 33, 35, 37 and 167. Use Python with python-flint 0.9.0 and a C++17 compiler with 128-bit integers. The full new exclusion at 482254 was not rerun for the transfer. The [small-prime](sources/research/portfolio-2026-12/totient/small-prime-check.log) and [large-prime](sources/research/portfolio-2026-12/totient/large-prime-check.log) logs are preserved research outputs.
* The Class 110 translation checked all 4,708 matched pairs through length 8 and 20 ranks each at lengths 12, 24 and 48. This is a finite test of the new implementation.
* The Class 129 count at length 40 was 111568301986120977293869696167 on both sides. Lean 4.33.1 with the local dependency build reported errors at lines 206, 212, 234, 253 and 256 of [Class129OriginalRight.lean](sources/research/inversion-sequences/Class129OriginalRight.lean#L206). See the [diagnostics](class129-errors.txt). The separate [Class 110 project](https://github.com/sunidhiashtekar/discoveries/tree/d6446316f6448b140ea01d1e85bc849346aa19fc) in `research/portfolio-2026-12/formal/class110` uses Lean 4.36.0.
* The independent Sylow enumeration returned order 2,880, subgroup order 64, dimension 45 and sum of squared character values 2,880.
* The [reviewer-assignment replay](STUDIES.md#recheck-the-formal-allocation-result) compiled and replayed four modules under Lean 4.36.0. The exact tie and reversal depend on `propext` and `Quot.sound`. Running `python3 tests/check_assignment_audit.py` in `studies/consensus-audit-depth` with NumPy and SciPy checked 200 small panels by enumeration. The raw ballot reconstruction and WMT25 download are separate checks.

## Boolean model audit

The first model-specific audit is [archived separately](../sunidhiashtekar/solves/biodivine-model-097/README.md). The later [symbolic checker revision](https://github.com/sunidhiashtekar/biodivine-boolean-models/tree/cfd22b2cf25b39c3935cb3633301b06a700b5f37) is the source for `biodivine/`. Run its tests in that full repository, where the model authors’ original files are available. All five tests passed locally, including the four published model cases, Boolean export comparison, witnesses and rejection of unsupported inputs.

```sh
git clone https://github.com/sunidhiashtekar/biodivine-boolean-models.git model-audit
cd model-audit
git checkout --detach cfd22b2cf25b39c3935cb3633301b06a700b5f37
python3 -m venv .audit-env
.audit-env/bin/python -m pip install biodivine-aeon==1.4.2
.audit-env/bin/python -B -m unittest discover -s tests -v
```

The [upstream submission](https://github.com/sybila/biodivine-boolean-models/pull/152) was open at the handoff check. Model terms remain with their respective authors and publishers.
