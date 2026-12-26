import Tables

/-!
# Certificate batches 11 through 20

Each part names twelve orders by their starting offset in the permutation list.
The kernel checks the concrete data here. The separate coverage proof in `All`
rules out a missing order. The extra reduction budget is confined to this batch.
-/

namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

def part120 : List (List ℕ) :=
  [[0, 1, 2, 4, 3, 5], [1, 0, 2, 4, 3, 5], [1, 2, 0, 4, 3, 5],
   [1, 2, 4, 0, 3, 5], [1, 2, 4, 3, 0, 5], [1, 2, 4, 3, 5, 0],
   [0, 2, 1, 4, 3, 5], [2, 0, 1, 4, 3, 5], [2, 1, 0, 4, 3, 5],
   [2, 1, 4, 0, 3, 5], [2, 1, 4, 3, 0, 5], [2, 1, 4, 3, 5, 0]]
theorem done120 : part120.all (check data witness) = true := by decide +kernel

def part132 : List (List ℕ) :=
  [[0, 2, 4, 1, 3, 5], [2, 0, 4, 1, 3, 5], [2, 4, 0, 1, 3, 5],
   [2, 4, 1, 0, 3, 5], [2, 4, 1, 3, 0, 5], [2, 4, 1, 3, 5, 0],
   [0, 2, 4, 3, 1, 5], [2, 0, 4, 3, 1, 5], [2, 4, 0, 3, 1, 5],
   [2, 4, 3, 0, 1, 5], [2, 4, 3, 1, 0, 5], [2, 4, 3, 1, 5, 0]]
theorem done132 : part132.all (check data witness) = true := by decide +kernel

def part144 : List (List ℕ) :=
  [[0, 2, 4, 3, 5, 1], [2, 0, 4, 3, 5, 1], [2, 4, 0, 3, 5, 1],
   [2, 4, 3, 0, 5, 1], [2, 4, 3, 5, 0, 1], [2, 4, 3, 5, 1, 0],
   [0, 1, 4, 2, 3, 5], [1, 0, 4, 2, 3, 5], [1, 4, 0, 2, 3, 5],
   [1, 4, 2, 0, 3, 5], [1, 4, 2, 3, 0, 5], [1, 4, 2, 3, 5, 0]]
theorem done144 : part144.all (check data witness) = true := by decide +kernel

def part156 : List (List ℕ) :=
  [[0, 4, 1, 2, 3, 5], [4, 0, 1, 2, 3, 5], [4, 1, 0, 2, 3, 5],
   [4, 1, 2, 0, 3, 5], [4, 1, 2, 3, 0, 5], [4, 1, 2, 3, 5, 0],
   [0, 4, 2, 1, 3, 5], [4, 0, 2, 1, 3, 5], [4, 2, 0, 1, 3, 5],
   [4, 2, 1, 0, 3, 5], [4, 2, 1, 3, 0, 5], [4, 2, 1, 3, 5, 0]]
theorem done156 : part156.all (check data witness) = true := by decide +kernel

def part168 : List (List ℕ) :=
  [[0, 4, 2, 3, 1, 5], [4, 0, 2, 3, 1, 5], [4, 2, 0, 3, 1, 5],
   [4, 2, 3, 0, 1, 5], [4, 2, 3, 1, 0, 5], [4, 2, 3, 1, 5, 0],
   [0, 4, 2, 3, 5, 1], [4, 0, 2, 3, 5, 1], [4, 2, 0, 3, 5, 1],
   [4, 2, 3, 0, 5, 1], [4, 2, 3, 5, 0, 1], [4, 2, 3, 5, 1, 0]]
theorem done168 : part168.all (check data witness) = true := by decide +kernel

def part180 : List (List ℕ) :=
  [[0, 1, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 2, 5],
   [1, 4, 3, 0, 2, 5], [1, 4, 3, 2, 0, 5], [1, 4, 3, 2, 5, 0],
   [0, 4, 1, 3, 2, 5], [4, 0, 1, 3, 2, 5], [4, 1, 0, 3, 2, 5],
   [4, 1, 3, 0, 2, 5], [4, 1, 3, 2, 0, 5], [4, 1, 3, 2, 5, 0]]
theorem done180 : part180.all (check data witness) = true := by decide +kernel

def part192 : List (List ℕ) :=
  [[0, 4, 3, 1, 2, 5], [4, 0, 3, 1, 2, 5], [4, 3, 0, 1, 2, 5],
   [4, 3, 1, 0, 2, 5], [4, 3, 1, 2, 0, 5], [4, 3, 1, 2, 5, 0],
   [0, 4, 3, 2, 1, 5], [4, 0, 3, 2, 1, 5], [4, 3, 0, 2, 1, 5],
   [4, 3, 2, 0, 1, 5], [4, 3, 2, 1, 0, 5], [4, 3, 2, 1, 5, 0]]
theorem done192 : part192.all (check data witness) = true := by decide +kernel

def part204 : List (List ℕ) :=
  [[0, 4, 3, 2, 5, 1], [4, 0, 3, 2, 5, 1], [4, 3, 0, 2, 5, 1],
   [4, 3, 2, 0, 5, 1], [4, 3, 2, 5, 0, 1], [4, 3, 2, 5, 1, 0],
   [0, 1, 4, 3, 5, 2], [1, 0, 4, 3, 5, 2], [1, 4, 0, 3, 5, 2],
   [1, 4, 3, 0, 5, 2], [1, 4, 3, 5, 0, 2], [1, 4, 3, 5, 2, 0]]
theorem done204 : part204.all (check data witness) = true := by decide +kernel

def part216 : List (List ℕ) :=
  [[0, 4, 1, 3, 5, 2], [4, 0, 1, 3, 5, 2], [4, 1, 0, 3, 5, 2],
   [4, 1, 3, 0, 5, 2], [4, 1, 3, 5, 0, 2], [4, 1, 3, 5, 2, 0],
   [0, 4, 3, 1, 5, 2], [4, 0, 3, 1, 5, 2], [4, 3, 0, 1, 5, 2],
   [4, 3, 1, 0, 5, 2], [4, 3, 1, 5, 0, 2], [4, 3, 1, 5, 2, 0]]
theorem done216 : part216.all (check data witness) = true := by decide +kernel

def part228 : List (List ℕ) :=
  [[0, 4, 3, 5, 1, 2], [4, 0, 3, 5, 1, 2], [4, 3, 0, 5, 1, 2],
   [4, 3, 5, 0, 1, 2], [4, 3, 5, 1, 0, 2], [4, 3, 5, 1, 2, 0],
   [0, 4, 3, 5, 2, 1], [4, 0, 3, 5, 2, 1], [4, 3, 0, 5, 2, 1],
   [4, 3, 5, 0, 2, 1], [4, 3, 5, 2, 0, 1], [4, 3, 5, 2, 1, 0]]
theorem done228 : part228.all (check data witness) = true := by decide +kernel

end Seven
