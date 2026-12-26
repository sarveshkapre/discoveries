import Tables

/-!
# Certificate batches 21 through 30

Each part names twelve orders by their starting offset in the permutation list.
The kernel checks the concrete data here. The separate coverage proof in `All`
rules out a missing order. The extra reduction budget is confined to this batch.
-/

namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

def part240 : List (List ℕ) :=
  [[0, 1, 2, 4, 5, 3], [1, 0, 2, 4, 5, 3], [1, 2, 0, 4, 5, 3],
   [1, 2, 4, 0, 5, 3], [1, 2, 4, 5, 0, 3], [1, 2, 4, 5, 3, 0],
   [0, 2, 1, 4, 5, 3], [2, 0, 1, 4, 5, 3], [2, 1, 0, 4, 5, 3],
   [2, 1, 4, 0, 5, 3], [2, 1, 4, 5, 0, 3], [2, 1, 4, 5, 3, 0]]
theorem done240 : part240.all (check data witness) = true := by decide +kernel

def part252 : List (List ℕ) :=
  [[0, 2, 4, 1, 5, 3], [2, 0, 4, 1, 5, 3], [2, 4, 0, 1, 5, 3],
   [2, 4, 1, 0, 5, 3], [2, 4, 1, 5, 0, 3], [2, 4, 1, 5, 3, 0],
   [0, 2, 4, 5, 1, 3], [2, 0, 4, 5, 1, 3], [2, 4, 0, 5, 1, 3],
   [2, 4, 5, 0, 1, 3], [2, 4, 5, 1, 0, 3], [2, 4, 5, 1, 3, 0]]
theorem done252 : part252.all (check data witness) = true := by decide +kernel

def part264 : List (List ℕ) :=
  [[0, 2, 4, 5, 3, 1], [2, 0, 4, 5, 3, 1], [2, 4, 0, 5, 3, 1],
   [2, 4, 5, 0, 3, 1], [2, 4, 5, 3, 0, 1], [2, 4, 5, 3, 1, 0],
   [0, 1, 4, 2, 5, 3], [1, 0, 4, 2, 5, 3], [1, 4, 0, 2, 5, 3],
   [1, 4, 2, 0, 5, 3], [1, 4, 2, 5, 0, 3], [1, 4, 2, 5, 3, 0]]
theorem done264 : part264.all (check data witness) = true := by decide +kernel

def part276 : List (List ℕ) :=
  [[0, 4, 1, 2, 5, 3], [4, 0, 1, 2, 5, 3], [4, 1, 0, 2, 5, 3],
   [4, 1, 2, 0, 5, 3], [4, 1, 2, 5, 0, 3], [4, 1, 2, 5, 3, 0],
   [0, 4, 2, 1, 5, 3], [4, 0, 2, 1, 5, 3], [4, 2, 0, 1, 5, 3],
   [4, 2, 1, 0, 5, 3], [4, 2, 1, 5, 0, 3], [4, 2, 1, 5, 3, 0]]
theorem done276 : part276.all (check data witness) = true := by decide +kernel

def part288 : List (List ℕ) :=
  [[0, 4, 2, 5, 1, 3], [4, 0, 2, 5, 1, 3], [4, 2, 0, 5, 1, 3],
   [4, 2, 5, 0, 1, 3], [4, 2, 5, 1, 0, 3], [4, 2, 5, 1, 3, 0],
   [0, 4, 2, 5, 3, 1], [4, 0, 2, 5, 3, 1], [4, 2, 0, 5, 3, 1],
   [4, 2, 5, 0, 3, 1], [4, 2, 5, 3, 0, 1], [4, 2, 5, 3, 1, 0]]
theorem done288 : part288.all (check data witness) = true := by decide +kernel

def part300 : List (List ℕ) :=
  [[0, 1, 4, 5, 2, 3], [1, 0, 4, 5, 2, 3], [1, 4, 0, 5, 2, 3],
   [1, 4, 5, 0, 2, 3], [1, 4, 5, 2, 0, 3], [1, 4, 5, 2, 3, 0],
   [0, 4, 1, 5, 2, 3], [4, 0, 1, 5, 2, 3], [4, 1, 0, 5, 2, 3],
   [4, 1, 5, 0, 2, 3], [4, 1, 5, 2, 0, 3], [4, 1, 5, 2, 3, 0]]
theorem done300 : part300.all (check data witness) = true := by decide +kernel

def part312 : List (List ℕ) :=
  [[0, 4, 5, 1, 2, 3], [4, 0, 5, 1, 2, 3], [4, 5, 0, 1, 2, 3],
   [4, 5, 1, 0, 2, 3], [4, 5, 1, 2, 0, 3], [4, 5, 1, 2, 3, 0],
   [0, 4, 5, 2, 1, 3], [4, 0, 5, 2, 1, 3], [4, 5, 0, 2, 1, 3],
   [4, 5, 2, 0, 1, 3], [4, 5, 2, 1, 0, 3], [4, 5, 2, 1, 3, 0]]
theorem done312 : part312.all (check data witness) = true := by decide +kernel

def part324 : List (List ℕ) :=
  [[0, 4, 5, 2, 3, 1], [4, 0, 5, 2, 3, 1], [4, 5, 0, 2, 3, 1],
   [4, 5, 2, 0, 3, 1], [4, 5, 2, 3, 0, 1], [4, 5, 2, 3, 1, 0],
   [0, 1, 4, 5, 3, 2], [1, 0, 4, 5, 3, 2], [1, 4, 0, 5, 3, 2],
   [1, 4, 5, 0, 3, 2], [1, 4, 5, 3, 0, 2], [1, 4, 5, 3, 2, 0]]
theorem done324 : part324.all (check data witness) = true := by decide +kernel

def part336 : List (List ℕ) :=
  [[0, 4, 1, 5, 3, 2], [4, 0, 1, 5, 3, 2], [4, 1, 0, 5, 3, 2],
   [4, 1, 5, 0, 3, 2], [4, 1, 5, 3, 0, 2], [4, 1, 5, 3, 2, 0],
   [0, 4, 5, 1, 3, 2], [4, 0, 5, 1, 3, 2], [4, 5, 0, 1, 3, 2],
   [4, 5, 1, 0, 3, 2], [4, 5, 1, 3, 0, 2], [4, 5, 1, 3, 2, 0]]
theorem done336 : part336.all (check data witness) = true := by decide +kernel

def part348 : List (List ℕ) :=
  [[0, 4, 5, 3, 1, 2], [4, 0, 5, 3, 1, 2], [4, 5, 0, 3, 1, 2],
   [4, 5, 3, 0, 1, 2], [4, 5, 3, 1, 0, 2], [4, 5, 3, 1, 2, 0],
   [0, 4, 5, 3, 2, 1], [4, 0, 5, 3, 2, 1], [4, 5, 0, 3, 2, 1],
   [4, 5, 3, 0, 2, 1], [4, 5, 3, 2, 0, 1], [4, 5, 3, 2, 1, 0]]
theorem done348 : part348.all (check data witness) = true := by decide +kernel

end Seven
