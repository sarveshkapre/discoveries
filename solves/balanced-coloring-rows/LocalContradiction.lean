import PriceLimit
import LocalEnvelope
import CostMatrix

/-! End-to-end contradiction for the abstract arrays extracted from the
    minimum partition. The hypotheses state exactly what the graph
    argument in the manuscript must provide. -/
namespace LocalContradiction
open Finset CostMatrix
variable {V I : Type*} [Fintype V] [Fintype I]

theorem impossible (r s E Z : ℝ) (d M : I → ℝ) (n : V → I → ℝ)
    (hs : 5 ≤ s) (hr : 7*s*(s-3)+2 ≤ r)
    (floor_bound : 2*E ≤ r*s*(s-3)+4*s-2)
    (stability : (∑ i, M i) ≤ E) (cost : Z ≤ 2*E)
    (scale : r*(∑ i, d i)=1)
    (up : ∀ i, (r-1)*(r*d i) ≤ ∑ j, M j)
    (down : ∀ i, -(r-1)*(r*d i) ≤ ∑ j, M j)
    (hn : ∀ x i, 0 ≤ n x i)
    (edges : ∀ i, (∑ x, n x i)*r ≤ Z) (twice : (∑ i, ∑ x, n x i)*r = 2*Z)
    (cap : ∀ i, PriceLimit.available r (d i) (M i) (fun x => n x i))
    (miss : V → Finset V) (sym : ∀ x y, y ∈ miss x ↔ x ∈ miss y)
    (count : (∑ x, ((miss x).card : ℝ)) = 2*(∑ i, M i))
    (single : ∀ x, 0 < (miss x).card → ∃ i, (miss x).card / r ≤ 1+d i-n x i ∧
         7*((miss x).card / r)*(1+d i-n x i) ≤ 1)
    (double : ∀ x y, y ∈ miss x → ∃ i j, i ≠ j ∧
         7*free d n x y i * free d n x y j ≤ 1) : False := by
  obtain ⟨big,poly⟩ := LocalEnvelope.threshold s r hs hr
  have pos : 0 < r := by linarith
  have hz : 7*Z ≤ r^2 := by linarith
  have mass (i : I) : 7*(∑ x, n x i) ≤ r := by
    apply le_of_mul_le_mul_right _ pos
    linarith [edges i]
  have small := LocalEnvelope.leftover r Z (2*∑ i, ∑ x, n x i) big hz (by linarith)
  have hd (i : I) : -(73/1000) ≤ d i ∧ d i ≤ 73/1000 := by
    obtain ⟨l,h⟩ := LocalEnvelope.row r (r*d i) (∑ j, M j) big (by linarith) (up i) (down i)
    constructor <;> apply le_of_mul_le_mul_left _ pos <;> linarith
  have lower := cover r pos d n hd hn miss sym single double
  rw [count] at lower
  have upper := PriceLimit.total r d M n hn (fun i => (hd i).1) scale cap mass
  exact PairPayments.inconsistent _ _ _ _ small lower upper

#print axioms impossible
end LocalContradiction
