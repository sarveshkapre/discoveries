import BlockingPair
import PairPayments

/-! An arbitrary normalized contact matrix, with contact set to zero
    in a vertex's own row. Missing pairs are counted in both orders. -/
namespace CostMatrix
open Finset FractionalPrice
variable {V I : Type*} [Fintype V] [Fintype I]
noncomputable section

def bill (d : I → ℝ) (n : V → I → ℝ) (x : V) := ∑ i, paid (d i) (n x i)
def free (d : I → ℝ) (n : V → I → ℝ) (x y : V) (i : I) :=
  max 0 (1 + d i - n x i - n y i)

omit [Fintype V] in
theorem both (d : I → ℝ) (n : V → I → ℝ) (x y : V) (j k : I)
    (diff : j ≠ k) (hn : ∀ v i, 0 ≤ n v i) :
    (paid (d j) (n x j) + paid (d j) (n y j)) +
    (paid (d k) (n x k) + paid (d k) (n y k)) ≤ bill d n x + bill d n y := by
  classical
  unfold bill
  rw [← sum_add_distrib]
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({j,k} : Finset I))
    (f := fun i => paid (d i) (n x i) + paid (d i) (n y i))
    (fun i _ _ => add_nonneg (bounds _ _ (hn x i)).2.2.2 (bounds _ _ (hn y i)).2.2.2)
  simpa [diff] using h

theorem cover (r : ℝ) (hr : 0 < r) (d : I → ℝ) (n : V → I → ℝ)
    (hd : ∀ i, -(73/1000) ≤ d i ∧ d i ≤ 73/1000) (hn : ∀ x i, 0 ≤ n x i)
    (miss : V → Finset V) (sym : ∀ x y, y ∈ miss x ↔ x ∈ miss y)
    (single : ∀ x, 0 < (miss x).card → ∃ i, (miss x).card / r ≤ 1+d i-n x i ∧
         7*((miss x).card / r)*(1+d i-n x i) ≤ 1)
    (double : ∀ x y, y ∈ miss x → ∃ i j, i ≠ j ∧
        7*free d n x y i * free d n x y j ≤ 1) :
    ∑ x, ((miss x).card : ℝ) ≤ 2*r*∑ x, bill d n x := by
  classical
  have pos (x : V) : 0 ≤ bill d n x :=
    sum_nonneg (fun i _ => (bounds _ _ (hn x i)).2.2.2)
  have low (x : V) (p : 0 < (miss x).card) (u : bill d n x < (miss x).card / r) :
      (miss x).card / r < 3/10 := by
    obtain ⟨i,le,block⟩ := single x p
    apply BlockingPair.one _ _ _ _ (hd i).1 le block _ u
    rw [show 1+d i-(1+d i-n x i) = n x i by ring]
    exact single_le_sum (f := fun j => paid (d j) (n x j))
      (fun j _ => (bounds _ _ (hn x j)).2.2.2) (mem_univ i)
  apply PairPayments.account r hr _ pos miss sym
  intro x y h
  have hx := Finset.card_pos.mpr (show (miss x).Nonempty from ⟨y,h⟩)
  have hy := Finset.card_pos.mpr (show (miss y).Nonempty from ⟨x,(sym x y).mp h⟩)
  obtain ⟨i,j,ne,small⟩ := double x y h
  have nn (k : I) : 0 ≤ paid (d k) (n x k)+paid (d k) (n y k) :=
    add_nonneg (bounds _ _ (hn x k)).2.2.2 (bounds _ _ (hn y k)).2.2.2
  have rows (k : I) := two (d k) (n x k) (n y k) (free d n x y k) (hd k).1 (hd k).2
    (by unfold free; linarith [le_max_right (0:ℝ) (1+d k-n x k-n y k)])
  exact BlockingPair.pair _ _ _ _ _ _ _ _ (by positivity) (by positivity) (pos x) (pos y)
    (low x hx) (low y hy) (nn i) (nn j)
    (by linarith [rows i]) (by linarith [rows j]) (both d n x y i j ne hn) small

end
#print axioms both
#print axioms cover
end CostMatrix
