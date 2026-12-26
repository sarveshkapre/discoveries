import Tables

/-!
# Certificate batches 41 through 50

Each part names twelve orders by their starting offset in the permutation list.
The kernel checks the concrete data here. The separate coverage proof in `All`
rules out a missing order. The extra reduction budget is confined to this batch.
-/

namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

def part480 : List (List ℕ) :=
  [[0, 1, 2, 5, 3, 4], [1, 0, 2, 5, 3, 4], [1, 2, 0, 5, 3, 4],
   [1, 2, 5, 0, 3, 4], [1, 2, 5, 3, 0, 4], [1, 2, 5, 3, 4, 0],
   [0, 2, 1, 5, 3, 4], [2, 0, 1, 5, 3, 4], [2, 1, 0, 5, 3, 4],
   [2, 1, 5, 0, 3, 4], [2, 1, 5, 3, 0, 4], [2, 1, 5, 3, 4, 0]]
theorem done480 : part480.all (check data witness) = true := by decide +kernel

def part492 : List (List ℕ) :=
  [[0, 2, 5, 1, 3, 4], [2, 0, 5, 1, 3, 4], [2, 5, 0, 1, 3, 4],
   [2, 5, 1, 0, 3, 4], [2, 5, 1, 3, 0, 4], [2, 5, 1, 3, 4, 0],
   [0, 2, 5, 3, 1, 4], [2, 0, 5, 3, 1, 4], [2, 5, 0, 3, 1, 4],
   [2, 5, 3, 0, 1, 4], [2, 5, 3, 1, 0, 4], [2, 5, 3, 1, 4, 0]]
theorem done492 : part492.all (check data witness) = true := by decide +kernel

def part504 : List (List ℕ) :=
  [[0, 2, 5, 3, 4, 1], [2, 0, 5, 3, 4, 1], [2, 5, 0, 3, 4, 1],
   [2, 5, 3, 0, 4, 1], [2, 5, 3, 4, 0, 1], [2, 5, 3, 4, 1, 0],
   [0, 1, 5, 2, 3, 4], [1, 0, 5, 2, 3, 4], [1, 5, 0, 2, 3, 4],
   [1, 5, 2, 0, 3, 4], [1, 5, 2, 3, 0, 4], [1, 5, 2, 3, 4, 0]]
theorem done504 : part504.all (check data witness) = true := by decide +kernel

def part516 : List (List ℕ) :=
  [[0, 5, 1, 2, 3, 4], [5, 0, 1, 2, 3, 4], [5, 1, 0, 2, 3, 4],
   [5, 1, 2, 0, 3, 4], [5, 1, 2, 3, 0, 4], [5, 1, 2, 3, 4, 0],
   [0, 5, 2, 1, 3, 4], [5, 0, 2, 1, 3, 4], [5, 2, 0, 1, 3, 4],
   [5, 2, 1, 0, 3, 4], [5, 2, 1, 3, 0, 4], [5, 2, 1, 3, 4, 0]]
theorem done516 : part516.all (check data witness) = true := by decide +kernel

def part528 : List (List ℕ) :=
  [[0, 5, 2, 3, 1, 4], [5, 0, 2, 3, 1, 4], [5, 2, 0, 3, 1, 4],
   [5, 2, 3, 0, 1, 4], [5, 2, 3, 1, 0, 4], [5, 2, 3, 1, 4, 0],
   [0, 5, 2, 3, 4, 1], [5, 0, 2, 3, 4, 1], [5, 2, 0, 3, 4, 1],
   [5, 2, 3, 0, 4, 1], [5, 2, 3, 4, 0, 1], [5, 2, 3, 4, 1, 0]]
theorem done528 : part528.all (check data witness) = true := by decide +kernel

def part540 : List (List ℕ) :=
  [[0, 1, 5, 3, 2, 4], [1, 0, 5, 3, 2, 4], [1, 5, 0, 3, 2, 4],
   [1, 5, 3, 0, 2, 4], [1, 5, 3, 2, 0, 4], [1, 5, 3, 2, 4, 0],
   [0, 5, 1, 3, 2, 4], [5, 0, 1, 3, 2, 4], [5, 1, 0, 3, 2, 4],
   [5, 1, 3, 0, 2, 4], [5, 1, 3, 2, 0, 4], [5, 1, 3, 2, 4, 0]]
theorem done540 : part540.all (check data witness) = true := by decide +kernel

def part552 : List (List ℕ) :=
  [[0, 5, 3, 1, 2, 4], [5, 0, 3, 1, 2, 4], [5, 3, 0, 1, 2, 4],
   [5, 3, 1, 0, 2, 4], [5, 3, 1, 2, 0, 4], [5, 3, 1, 2, 4, 0],
   [0, 5, 3, 2, 1, 4], [5, 0, 3, 2, 1, 4], [5, 3, 0, 2, 1, 4],
   [5, 3, 2, 0, 1, 4], [5, 3, 2, 1, 0, 4], [5, 3, 2, 1, 4, 0]]
theorem done552 : part552.all (check data witness) = true := by decide +kernel

def part564 : List (List ℕ) :=
  [[0, 5, 3, 2, 4, 1], [5, 0, 3, 2, 4, 1], [5, 3, 0, 2, 4, 1],
   [5, 3, 2, 0, 4, 1], [5, 3, 2, 4, 0, 1], [5, 3, 2, 4, 1, 0],
   [0, 1, 5, 3, 4, 2], [1, 0, 5, 3, 4, 2], [1, 5, 0, 3, 4, 2],
   [1, 5, 3, 0, 4, 2], [1, 5, 3, 4, 0, 2], [1, 5, 3, 4, 2, 0]]
theorem done564 : part564.all (check data witness) = true := by decide +kernel

def part576 : List (List ℕ) :=
  [[0, 5, 1, 3, 4, 2], [5, 0, 1, 3, 4, 2], [5, 1, 0, 3, 4, 2],
   [5, 1, 3, 0, 4, 2], [5, 1, 3, 4, 0, 2], [5, 1, 3, 4, 2, 0],
   [0, 5, 3, 1, 4, 2], [5, 0, 3, 1, 4, 2], [5, 3, 0, 1, 4, 2],
   [5, 3, 1, 0, 4, 2], [5, 3, 1, 4, 0, 2], [5, 3, 1, 4, 2, 0]]
theorem done576 : part576.all (check data witness) = true := by decide +kernel

def part588 : List (List ℕ) :=
  [[0, 5, 3, 4, 1, 2], [5, 0, 3, 4, 1, 2], [5, 3, 0, 4, 1, 2],
   [5, 3, 4, 0, 1, 2], [5, 3, 4, 1, 0, 2], [5, 3, 4, 1, 2, 0],
   [0, 5, 3, 4, 2, 1], [5, 0, 3, 4, 2, 1], [5, 3, 0, 4, 2, 1],
   [5, 3, 4, 0, 2, 1], [5, 3, 4, 2, 0, 1], [5, 3, 4, 2, 1, 0]]
theorem done588 : part588.all (check data witness) = true := by decide +kernel

end Seven
