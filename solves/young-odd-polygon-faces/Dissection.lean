import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- The counting argument after passing from geometry to incidences.
The hypotheses on geometric crossings and the finite chart calculations
are established separately in the paper and the two programs. -/
namespace Dissection

/-- The amount charged to one chord at a point with j other chords. -/
def share (j : ℕ) : ℚ := (j : ℚ) / ((j : ℚ) + 1)

/-- Identifying two parameter classes can only lower the total charge. -/
theorem merge_le (a b : ℕ) : share (a+b) ≤ share a + share b := by
  have gap : share a + share b - share (a+b) =
      (a : ℚ) * b * (a + (b : ℚ) + 2) /
        (((a : ℚ) + 1) * (b + (1 : ℚ)) * ((a : ℚ) + b + 1)) := by
    unfold share
    push_cast
    field_simp
    <;> ring
  apply sub_nonneg.mp
  rw [gap]
  positivity

theorem bucket_le (sizes : List ℕ) :
    share sizes.sum ≤ (sizes.map share).sum := by
  induction sizes with
  | nil => simp [share]
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (merge_le a l.sum).trans (add_le_add_right ih _)

theorem buckets_le (groups : List (List ℕ)) :
    (groups.map (fun part => share part.sum)).sum ≤
    (groups.flatten.map share).sum := by
  induction groups with
  | nil => simp
  | cons part groups ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    exact add_le_add (bucket_le part) ih

/-- q reflected pairs and the axis save at least q from the pair count.
The integer expression is twice the correction. -/
theorem axis_loss (q : ℕ) :
    (2*q+1)*(2*q) - 2*(2*q) ≥ 2*q := by
  rcases q with _|q
  · decide
  · rw [ge_iff_le, Nat.le_sub_iff_add_le (by nlinarith)]
    nlinarith

def pairCount (N : ℚ) := N*N*(N-1)*(N-2)/6
def young (n : ℚ) := n*(2*n+1)*(4*n^2-3*n+5)/3

theorem upper_identity (n : ℚ) (N : ℚ) (h : N = 2*n+1) :
    1 + N*(N-2) + pairCount N - (N-1)*(N-2)/2 - N*n*(n-1) =
    young n := by
  subst N
  unfold pairCount young
  ring

/-- S singletons and T double buckets in one set of rotation representatives
give the conjectured lower value whenever these two incidence totals hold. -/
theorem lower_identity (n N S T : ℚ) (h : N = 2*n+1)
    (counts : S+2*T+N-1 = N*(N-1)*(N-2)/3)
    (doubles : T = 3*n*(n-1)) :
    1 + N*(N-2) + (N-1) + N*(S/2 + 2*T/3) = young n := by
  have hS : S = N*(N-1)*(N-2)/3 - 2*T - N + 1 := by linarith
  rw [hS,doubles,h]
  unfold young
  ring

#print axioms buckets_le
#print axioms axis_loss
#print axioms upper_identity
#print axioms lower_identity

end Dissection
