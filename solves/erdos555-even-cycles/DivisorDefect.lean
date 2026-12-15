import Mathlib

/-! Express the saving as a sum over the fixed universe of short orders.
    Maximal orders contribute width minus one. A nonmaximal order
    contributes its entire width. -/
namespace DivisorDefect

def lower (s : Finset ℕ) (i : ℕ) : Prop :=
  ∃ j ∈ s, i ≠ j ∧ i ∣ j

open scoped Classical
noncomputable section

def bonus (w : ℕ → ℕ) (s : Finset ℕ) (i : ℕ) : ℕ :=
  if i ∈ s then if lower s i then w i else w i - 1 else 0

theorem monotone {a b : Finset ℕ} (sub : a ⊆ b) (w : ℕ → ℕ) (i : ℕ) :
    bonus w a i ≤ bonus w b i := by
  by_cases h : i ∈ a
  · have eq : lower a i → lower b i := by
      rintro ⟨j,mem,ne,dv⟩
      exact ⟨j,sub mem,ne,dv⟩
    simp only [bonus,ite_eq_left h,ite_eq_left (sub h)]
    split_ifs <;> first | omega | tauto
  · simp [bonus,h]

theorem odd_loss {s U : Finset ℕ} {w : ℕ → ℕ} (sub : s ⊆ U)
    (two : 2 ∈ U) (four : 4 ∈ U) (odd : 2 ∉ s) (pos : 0 < w 2) :
    (∑ i ∈ U, bonus w s i) < ∑ i ∈ U, bonus w U i := by
  refine Finset.sum_lt_sum (fun i _ => monotone sub w i) ⟨2,two,?_⟩
  have h : lower U 2 := ⟨4,four,by decide,by decide⟩
  simpa [bonus,two,h,odd] using pos

theorem expand {s U : Finset ℕ} {w : ℕ → ℕ} (sub : s ⊆ U)
    (pos : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ U, bonus w s i) + (s.filter (fun i => ¬ lower s i)).card =
      ∑ i ∈ s, w i := by
  have eq : (∑ i ∈ s, bonus w s i) = ∑ i ∈ U, bonus w s i :=
    Finset.sum_subset sub (fun i _ hi => by simp [bonus,hi])
  rw [← eq,Finset.card_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have := pos i hi
  simp only [bonus,ite_eq_left hi]
  split_ifs <;> omega

end
#print axioms monotone
#print axioms odd_loss
#print axioms expand
end DivisorDefect
