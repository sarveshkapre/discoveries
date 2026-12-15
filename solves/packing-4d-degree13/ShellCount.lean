import AxisTable

/-! Direct convolution check of the multiplicities used in AxisTable.
On shells through 14, each integer coordinate has absolute value at most 5.
Represent a signed coordinate as the difference of an index and 5. -/
namespace LatticeBound

def squares : List ℕ :=
  (List.range 11).map fun i => ((i-5)+(5-i))^2

def pairs : List ℕ := squares.flatMap fun x => squares.map fun y => x+y

def histogram : List ℕ := (List.range 29).map fun i => pairs.count i

def convolution (xs : List ℕ) (n : ℕ) : ℕ :=
  ((List.range (n+1)).map fun i => (xs[i]?.getD 0) * (xs[n-i]?.getD 0)).sum

lemma pair_count :
    histogram = [1,4,4,0,4,8,0,0,4,4,8,0,0,8,0,0,4,8,4,0,8,0,0,0,0,12,8,0,0] := by
  decide +kernel

theorem four_count (i : Node) :
    convolution histogram (2 * shell i) = multiplicity i := by
  rw [pair_count]
  revert i
  decide +kernel

#print axioms four_count
end LatticeBound
