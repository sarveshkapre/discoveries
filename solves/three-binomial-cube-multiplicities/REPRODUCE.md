# Running the multiplicity checks

The [proof guide](CREDITS.md) separates Lean, written arguments and finite calculations. Instructions in each of the eight notes under originals/ use that note's directory. Keep the sibling folders together, including the span-64 C++ sources.

## Formal part

Use Lean 4.36.0 with the checked-in Mathlib lock. From the package root, run

```sh
lake exe cache get
lake build
for mod in CubeMoments EqualMean SingleInput BinomialOrder CommonDescent CommonMoments CommonRoot NecessaryEight
do
  lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v "$mod"
done
```

The declaration necessary_eight is in [NecessaryEight.lean](NecessaryEight.lean). Compare with [the replay](replay.txt) for the separate kernel and axiom reports.

## Computational part

Use Python 3.11 or newer with assertions enabled, PARI/GP 2.17.4, a C++17 compiler (Clang or GCC) and, for the corresponding scripts, NumPy and SymPy. The build of the global equations and the auxiliary fixed-ratio computations can take many minutes each. Use a fresh working directory for generated data. The following commands check the large height bound. Run them from the package root. The output directory, program and two table files in these commands should be new.

```sh
set -e
python3 -IB recount_height.py
python3 -IB check_height_exceptions.py
(
  cd originals/eleven
  python3 -B replay.py --save eleven-replay
  python3 -B height.py eleven-replay first > first.txt
  python3 -B height.py eleven-replay second > second.txt
)
python3 -IB audit_tables.py originals/eleven/eleven-replay originals/eleven/first.txt originals/eleven/second.txt originals/eleven/verification.txt
c++ -std=c++17 -O3 sweep.cpp -o sweep
./sweep originals/eleven/first.txt originals/eleven/second.txt 1000000 numerator
./sweep originals/eleven/first.txt originals/eleven/second.txt 1000000 denominator
python3 -IB ratio_mask.py originals/eleven/verification.txt 1000000
```

The two counters process all signed pairs including nonreduced multiples. For a quicker comparison, replace 1000000 by 10000. Only the recorded bounds are claimed. The independent Python enumeration reads the masks from the original text receipt, whose exact agreement with the newly generated prime tables is required by audit_tables.py.

For the other computations see the commands under each note. In [replay.txt](replay.txt), bracketed paths identify the directory for each command. The default replay.py in originals/eleven can verify existing generated polynomials with `--reuse eleven-replay`. Compare stored and regenerated table rows before using a new bound. Avoid running two generation jobs into the same directory.
