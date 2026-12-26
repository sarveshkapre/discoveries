import Tables

/-!
# Certificate batches 31 through 40

Each part names twelve orders by their starting offset in the permutation list.
The kernel checks the concrete data here. The separate coverage proof in `All`
rules out a missing order. The extra reduction budget is confined to this batch.
-/

namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

def part360 : List (List ℕ) :=
  [[0, 1, 2, 3, 5, 4], [1, 0, 2, 3, 5, 4], [1, 2, 0, 3, 5, 4],
   [1, 2, 3, 0, 5, 4], [1, 2, 3, 5, 0, 4], [1, 2, 3, 5, 4, 0],
   [0, 2, 1, 3, 5, 4], [2, 0, 1, 3, 5, 4], [2, 1, 0, 3, 5, 4],
   [2, 1, 3, 0, 5, 4], [2, 1, 3, 5, 0, 4], [2, 1, 3, 5, 4, 0]]
theorem done360 : part360.all (check data witness) = true := by decide +kernel

def part372 : List (List ℕ) :=
  [[0, 2, 3, 1, 5, 4], [2, 0, 3, 1, 5, 4], [2, 3, 0, 1, 5, 4],
   [2, 3, 1, 0, 5, 4], [2, 3, 1, 5, 0, 4], [2, 3, 1, 5, 4, 0],
   [0, 2, 3, 5, 1, 4], [2, 0, 3, 5, 1, 4], [2, 3, 0, 5, 1, 4],
   [2, 3, 5, 0, 1, 4], [2, 3, 5, 1, 0, 4], [2, 3, 5, 1, 4, 0]]
theorem done372 : part372.all (check data witness) = true := by decide +kernel

def part384 : List (List ℕ) :=
  [[0, 2, 3, 5, 4, 1], [2, 0, 3, 5, 4, 1], [2, 3, 0, 5, 4, 1],
   [2, 3, 5, 0, 4, 1], [2, 3, 5, 4, 0, 1], [2, 3, 5, 4, 1, 0],
   [0, 1, 3, 2, 5, 4], [1, 0, 3, 2, 5, 4], [1, 3, 0, 2, 5, 4],
   [1, 3, 2, 0, 5, 4], [1, 3, 2, 5, 0, 4], [1, 3, 2, 5, 4, 0]]
theorem done384 : part384.all (check data witness) = true := by decide +kernel

def part396 : List (List ℕ) :=
  [[0, 3, 1, 2, 5, 4], [3, 0, 1, 2, 5, 4], [3, 1, 0, 2, 5, 4],
   [3, 1, 2, 0, 5, 4], [3, 1, 2, 5, 0, 4], [3, 1, 2, 5, 4, 0],
   [0, 3, 2, 1, 5, 4], [3, 0, 2, 1, 5, 4], [3, 2, 0, 1, 5, 4],
   [3, 2, 1, 0, 5, 4], [3, 2, 1, 5, 0, 4], [3, 2, 1, 5, 4, 0]]
theorem done396 : part396.all (check data witness) = true := by decide +kernel

def part408 : List (List ℕ) :=
  [[0, 3, 2, 5, 1, 4], [3, 0, 2, 5, 1, 4], [3, 2, 0, 5, 1, 4],
   [3, 2, 5, 0, 1, 4], [3, 2, 5, 1, 0, 4], [3, 2, 5, 1, 4, 0],
   [0, 3, 2, 5, 4, 1], [3, 0, 2, 5, 4, 1], [3, 2, 0, 5, 4, 1],
   [3, 2, 5, 0, 4, 1], [3, 2, 5, 4, 0, 1], [3, 2, 5, 4, 1, 0]]
theorem done408 : part408.all (check data witness) = true := by decide +kernel

def part420 : List (List ℕ) :=
  [[0, 1, 3, 5, 2, 4], [1, 0, 3, 5, 2, 4], [1, 3, 0, 5, 2, 4],
   [1, 3, 5, 0, 2, 4], [1, 3, 5, 2, 0, 4], [1, 3, 5, 2, 4, 0],
   [0, 3, 1, 5, 2, 4], [3, 0, 1, 5, 2, 4], [3, 1, 0, 5, 2, 4],
   [3, 1, 5, 0, 2, 4], [3, 1, 5, 2, 0, 4], [3, 1, 5, 2, 4, 0]]
theorem done420 : part420.all (check data witness) = true := by decide +kernel

def part432 : List (List ℕ) :=
  [[0, 3, 5, 1, 2, 4], [3, 0, 5, 1, 2, 4], [3, 5, 0, 1, 2, 4],
   [3, 5, 1, 0, 2, 4], [3, 5, 1, 2, 0, 4], [3, 5, 1, 2, 4, 0],
   [0, 3, 5, 2, 1, 4], [3, 0, 5, 2, 1, 4], [3, 5, 0, 2, 1, 4],
   [3, 5, 2, 0, 1, 4], [3, 5, 2, 1, 0, 4], [3, 5, 2, 1, 4, 0]]
theorem done432 : part432.all (check data witness) = true := by decide +kernel

def part444 : List (List ℕ) :=
  [[0, 3, 5, 2, 4, 1], [3, 0, 5, 2, 4, 1], [3, 5, 0, 2, 4, 1],
   [3, 5, 2, 0, 4, 1], [3, 5, 2, 4, 0, 1], [3, 5, 2, 4, 1, 0],
   [0, 1, 3, 5, 4, 2], [1, 0, 3, 5, 4, 2], [1, 3, 0, 5, 4, 2],
   [1, 3, 5, 0, 4, 2], [1, 3, 5, 4, 0, 2], [1, 3, 5, 4, 2, 0]]
theorem done444 : part444.all (check data witness) = true := by decide +kernel

def part456 : List (List ℕ) :=
  [[0, 3, 1, 5, 4, 2], [3, 0, 1, 5, 4, 2], [3, 1, 0, 5, 4, 2],
   [3, 1, 5, 0, 4, 2], [3, 1, 5, 4, 0, 2], [3, 1, 5, 4, 2, 0],
   [0, 3, 5, 1, 4, 2], [3, 0, 5, 1, 4, 2], [3, 5, 0, 1, 4, 2],
   [3, 5, 1, 0, 4, 2], [3, 5, 1, 4, 0, 2], [3, 5, 1, 4, 2, 0]]
theorem done456 : part456.all (check data witness) = true := by decide +kernel

def part468 : List (List ℕ) :=
  [[0, 3, 5, 4, 1, 2], [3, 0, 5, 4, 1, 2], [3, 5, 0, 4, 1, 2],
   [3, 5, 4, 0, 1, 2], [3, 5, 4, 1, 0, 2], [3, 5, 4, 1, 2, 0],
   [0, 3, 5, 4, 2, 1], [3, 0, 5, 4, 2, 1], [3, 5, 0, 4, 2, 1],
   [3, 5, 4, 0, 2, 1], [3, 5, 4, 2, 0, 1], [3, 5, 4, 2, 1, 0]]
theorem done468 : part468.all (check data witness) = true := by decide +kernel

end Seven
