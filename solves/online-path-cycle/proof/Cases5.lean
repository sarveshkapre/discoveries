import Tables

/-!
# Certificate batches 51 through 60

Each part names twelve orders by their starting offset in the permutation list.
The kernel checks the concrete data here. The separate coverage proof in `All`
rules out a missing order. The extra reduction budget is confined to this batch.
-/

namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

def part600 : List (List ℕ) :=
  [[0, 1, 2, 5, 4, 3], [1, 0, 2, 5, 4, 3], [1, 2, 0, 5, 4, 3],
   [1, 2, 5, 0, 4, 3], [1, 2, 5, 4, 0, 3], [1, 2, 5, 4, 3, 0],
   [0, 2, 1, 5, 4, 3], [2, 0, 1, 5, 4, 3], [2, 1, 0, 5, 4, 3],
   [2, 1, 5, 0, 4, 3], [2, 1, 5, 4, 0, 3], [2, 1, 5, 4, 3, 0]]
theorem done600 : part600.all (check data witness) = true := by decide +kernel

def part612 : List (List ℕ) :=
  [[0, 2, 5, 1, 4, 3], [2, 0, 5, 1, 4, 3], [2, 5, 0, 1, 4, 3],
   [2, 5, 1, 0, 4, 3], [2, 5, 1, 4, 0, 3], [2, 5, 1, 4, 3, 0],
   [0, 2, 5, 4, 1, 3], [2, 0, 5, 4, 1, 3], [2, 5, 0, 4, 1, 3],
   [2, 5, 4, 0, 1, 3], [2, 5, 4, 1, 0, 3], [2, 5, 4, 1, 3, 0]]
theorem done612 : part612.all (check data witness) = true := by decide +kernel

def part624 : List (List ℕ) :=
  [[0, 2, 5, 4, 3, 1], [2, 0, 5, 4, 3, 1], [2, 5, 0, 4, 3, 1],
   [2, 5, 4, 0, 3, 1], [2, 5, 4, 3, 0, 1], [2, 5, 4, 3, 1, 0],
   [0, 1, 5, 2, 4, 3], [1, 0, 5, 2, 4, 3], [1, 5, 0, 2, 4, 3],
   [1, 5, 2, 0, 4, 3], [1, 5, 2, 4, 0, 3], [1, 5, 2, 4, 3, 0]]
theorem done624 : part624.all (check data witness) = true := by decide +kernel

def part636 : List (List ℕ) :=
  [[0, 5, 1, 2, 4, 3], [5, 0, 1, 2, 4, 3], [5, 1, 0, 2, 4, 3],
   [5, 1, 2, 0, 4, 3], [5, 1, 2, 4, 0, 3], [5, 1, 2, 4, 3, 0],
   [0, 5, 2, 1, 4, 3], [5, 0, 2, 1, 4, 3], [5, 2, 0, 1, 4, 3],
   [5, 2, 1, 0, 4, 3], [5, 2, 1, 4, 0, 3], [5, 2, 1, 4, 3, 0]]
theorem done636 : part636.all (check data witness) = true := by decide +kernel

def part648 : List (List ℕ) :=
  [[0, 5, 2, 4, 1, 3], [5, 0, 2, 4, 1, 3], [5, 2, 0, 4, 1, 3],
   [5, 2, 4, 0, 1, 3], [5, 2, 4, 1, 0, 3], [5, 2, 4, 1, 3, 0],
   [0, 5, 2, 4, 3, 1], [5, 0, 2, 4, 3, 1], [5, 2, 0, 4, 3, 1],
   [5, 2, 4, 0, 3, 1], [5, 2, 4, 3, 0, 1], [5, 2, 4, 3, 1, 0]]
theorem done648 : part648.all (check data witness) = true := by decide +kernel

def part660 : List (List ℕ) :=
  [[0, 1, 5, 4, 2, 3], [1, 0, 5, 4, 2, 3], [1, 5, 0, 4, 2, 3],
   [1, 5, 4, 0, 2, 3], [1, 5, 4, 2, 0, 3], [1, 5, 4, 2, 3, 0],
   [0, 5, 1, 4, 2, 3], [5, 0, 1, 4, 2, 3], [5, 1, 0, 4, 2, 3],
   [5, 1, 4, 0, 2, 3], [5, 1, 4, 2, 0, 3], [5, 1, 4, 2, 3, 0]]
theorem done660 : part660.all (check data witness) = true := by decide +kernel

def part672 : List (List ℕ) :=
  [[0, 5, 4, 1, 2, 3], [5, 0, 4, 1, 2, 3], [5, 4, 0, 1, 2, 3],
   [5, 4, 1, 0, 2, 3], [5, 4, 1, 2, 0, 3], [5, 4, 1, 2, 3, 0],
   [0, 5, 4, 2, 1, 3], [5, 0, 4, 2, 1, 3], [5, 4, 0, 2, 1, 3],
   [5, 4, 2, 0, 1, 3], [5, 4, 2, 1, 0, 3], [5, 4, 2, 1, 3, 0]]
theorem done672 : part672.all (check data witness) = true := by decide +kernel

def part684 : List (List ℕ) :=
  [[0, 5, 4, 2, 3, 1], [5, 0, 4, 2, 3, 1], [5, 4, 0, 2, 3, 1],
   [5, 4, 2, 0, 3, 1], [5, 4, 2, 3, 0, 1], [5, 4, 2, 3, 1, 0],
   [0, 1, 5, 4, 3, 2], [1, 0, 5, 4, 3, 2], [1, 5, 0, 4, 3, 2],
   [1, 5, 4, 0, 3, 2], [1, 5, 4, 3, 0, 2], [1, 5, 4, 3, 2, 0]]
theorem done684 : part684.all (check data witness) = true := by decide +kernel

def part696 : List (List ℕ) :=
  [[0, 5, 1, 4, 3, 2], [5, 0, 1, 4, 3, 2], [5, 1, 0, 4, 3, 2],
   [5, 1, 4, 0, 3, 2], [5, 1, 4, 3, 0, 2], [5, 1, 4, 3, 2, 0],
   [0, 5, 4, 1, 3, 2], [5, 0, 4, 1, 3, 2], [5, 4, 0, 1, 3, 2],
   [5, 4, 1, 0, 3, 2], [5, 4, 1, 3, 0, 2], [5, 4, 1, 3, 2, 0]]
theorem done696 : part696.all (check data witness) = true := by decide +kernel

def part708 : List (List ℕ) :=
  [[0, 5, 4, 3, 1, 2], [5, 0, 4, 3, 1, 2], [5, 4, 0, 3, 1, 2],
   [5, 4, 3, 0, 1, 2], [5, 4, 3, 1, 0, 2], [5, 4, 3, 1, 2, 0],
   [0, 5, 4, 3, 2, 1], [5, 0, 4, 3, 2, 1], [5, 4, 0, 3, 2, 1],
   [5, 4, 3, 0, 2, 1], [5, 4, 3, 2, 0, 1], [5, 4, 3, 2, 1, 0]]
theorem done708 : part708.all (check data witness) = true := by decide +kernel

end Seven
