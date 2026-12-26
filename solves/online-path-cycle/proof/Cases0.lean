import Tables

/-!
# Certificate batches 1 through 10

Each part names twelve orders by their starting offset in the permutation list.
The kernel checks the concrete data here. The separate coverage proof in `All`
rules out a missing order. The extra reduction budget is confined to this batch.
-/

namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

def part0 : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [1, 0, 2, 3, 4, 5], [1, 2, 0, 3, 4, 5],
   [1, 2, 3, 0, 4, 5], [1, 2, 3, 4, 0, 5], [1, 2, 3, 4, 5, 0],
   [0, 2, 1, 3, 4, 5], [2, 0, 1, 3, 4, 5], [2, 1, 0, 3, 4, 5],
   [2, 1, 3, 0, 4, 5], [2, 1, 3, 4, 0, 5], [2, 1, 3, 4, 5, 0]]
theorem done0 : part0.all (check data witness) = true := by decide +kernel

def part12 : List (List ℕ) :=
  [[0, 2, 3, 1, 4, 5], [2, 0, 3, 1, 4, 5], [2, 3, 0, 1, 4, 5],
   [2, 3, 1, 0, 4, 5], [2, 3, 1, 4, 0, 5], [2, 3, 1, 4, 5, 0],
   [0, 2, 3, 4, 1, 5], [2, 0, 3, 4, 1, 5], [2, 3, 0, 4, 1, 5],
   [2, 3, 4, 0, 1, 5], [2, 3, 4, 1, 0, 5], [2, 3, 4, 1, 5, 0]]
theorem done12 : part12.all (check data witness) = true := by decide +kernel

def part24 : List (List ℕ) :=
  [[0, 2, 3, 4, 5, 1], [2, 0, 3, 4, 5, 1], [2, 3, 0, 4, 5, 1],
   [2, 3, 4, 0, 5, 1], [2, 3, 4, 5, 0, 1], [2, 3, 4, 5, 1, 0],
   [0, 1, 3, 2, 4, 5], [1, 0, 3, 2, 4, 5], [1, 3, 0, 2, 4, 5],
   [1, 3, 2, 0, 4, 5], [1, 3, 2, 4, 0, 5], [1, 3, 2, 4, 5, 0]]
theorem done24 : part24.all (check data witness) = true := by decide +kernel

def part36 : List (List ℕ) :=
  [[0, 3, 1, 2, 4, 5], [3, 0, 1, 2, 4, 5], [3, 1, 0, 2, 4, 5],
   [3, 1, 2, 0, 4, 5], [3, 1, 2, 4, 0, 5], [3, 1, 2, 4, 5, 0],
   [0, 3, 2, 1, 4, 5], [3, 0, 2, 1, 4, 5], [3, 2, 0, 1, 4, 5],
   [3, 2, 1, 0, 4, 5], [3, 2, 1, 4, 0, 5], [3, 2, 1, 4, 5, 0]]
theorem done36 : part36.all (check data witness) = true := by decide +kernel

def part48 : List (List ℕ) :=
  [[0, 3, 2, 4, 1, 5], [3, 0, 2, 4, 1, 5], [3, 2, 0, 4, 1, 5],
   [3, 2, 4, 0, 1, 5], [3, 2, 4, 1, 0, 5], [3, 2, 4, 1, 5, 0],
   [0, 3, 2, 4, 5, 1], [3, 0, 2, 4, 5, 1], [3, 2, 0, 4, 5, 1],
   [3, 2, 4, 0, 5, 1], [3, 2, 4, 5, 0, 1], [3, 2, 4, 5, 1, 0]]
theorem done48 : part48.all (check data witness) = true := by decide +kernel

def part60 : List (List ℕ) :=
  [[0, 1, 3, 4, 2, 5], [1, 0, 3, 4, 2, 5], [1, 3, 0, 4, 2, 5],
   [1, 3, 4, 0, 2, 5], [1, 3, 4, 2, 0, 5], [1, 3, 4, 2, 5, 0],
   [0, 3, 1, 4, 2, 5], [3, 0, 1, 4, 2, 5], [3, 1, 0, 4, 2, 5],
   [3, 1, 4, 0, 2, 5], [3, 1, 4, 2, 0, 5], [3, 1, 4, 2, 5, 0]]
theorem done60 : part60.all (check data witness) = true := by decide +kernel

def part72 : List (List ℕ) :=
  [[0, 3, 4, 1, 2, 5], [3, 0, 4, 1, 2, 5], [3, 4, 0, 1, 2, 5],
   [3, 4, 1, 0, 2, 5], [3, 4, 1, 2, 0, 5], [3, 4, 1, 2, 5, 0],
   [0, 3, 4, 2, 1, 5], [3, 0, 4, 2, 1, 5], [3, 4, 0, 2, 1, 5],
   [3, 4, 2, 0, 1, 5], [3, 4, 2, 1, 0, 5], [3, 4, 2, 1, 5, 0]]
theorem done72 : part72.all (check data witness) = true := by decide +kernel

def part84 : List (List ℕ) :=
  [[0, 3, 4, 2, 5, 1], [3, 0, 4, 2, 5, 1], [3, 4, 0, 2, 5, 1],
   [3, 4, 2, 0, 5, 1], [3, 4, 2, 5, 0, 1], [3, 4, 2, 5, 1, 0],
   [0, 1, 3, 4, 5, 2], [1, 0, 3, 4, 5, 2], [1, 3, 0, 4, 5, 2],
   [1, 3, 4, 0, 5, 2], [1, 3, 4, 5, 0, 2], [1, 3, 4, 5, 2, 0]]
theorem done84 : part84.all (check data witness) = true := by decide +kernel

def part96 : List (List ℕ) :=
  [[0, 3, 1, 4, 5, 2], [3, 0, 1, 4, 5, 2], [3, 1, 0, 4, 5, 2],
   [3, 1, 4, 0, 5, 2], [3, 1, 4, 5, 0, 2], [3, 1, 4, 5, 2, 0],
   [0, 3, 4, 1, 5, 2], [3, 0, 4, 1, 5, 2], [3, 4, 0, 1, 5, 2],
   [3, 4, 1, 0, 5, 2], [3, 4, 1, 5, 0, 2], [3, 4, 1, 5, 2, 0]]
theorem done96 : part96.all (check data witness) = true := by decide +kernel

def part108 : List (List ℕ) :=
  [[0, 3, 4, 5, 1, 2], [3, 0, 4, 5, 1, 2], [3, 4, 0, 5, 1, 2],
   [3, 4, 5, 0, 1, 2], [3, 4, 5, 1, 0, 2], [3, 4, 5, 1, 2, 0],
   [0, 3, 4, 5, 2, 1], [3, 0, 4, 5, 2, 1], [3, 4, 0, 5, 2, 1],
   [3, 4, 5, 0, 2, 1], [3, 4, 5, 2, 0, 1], [3, 4, 5, 2, 1, 0]]
theorem done108 : part108.all (check data witness) = true := by decide +kernel

end Seven
