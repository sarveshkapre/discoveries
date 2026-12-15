import Classify
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


theorem paid (ht : High 1 t) (h : ∀ s ∈ A, High 1 s ∧ s ≠ 0 ∧ Safe s t) :
    ∑ s ∈ A, flow s t ≤ 257/512 * toll t := by
  let P := fun s => Ordinary s t
  have a := ordinary_bound (A:=A.filter P) ht (by
    intro s m
    obtain ⟨k,g⟩ := Finset.mem_filter.mp m
    exact ⟨(h s k).1,(h s k).2.1,g⟩)
  have b := exchange_bound (A:=A.filter (fun s => ¬P s)) ht (by
    intro s m
    obtain ⟨k,g⟩ := Finset.mem_filter.mp m
    exact ⟨(h s k).1,(h s k).2.2.resolve_left g⟩)
  rw [←Finset.sum_filter_add_sum_filter_not A P]
  linarith

theorem safe_control : Control Safe := by
  intro t A ht h
  exact (paid ht h).trans (mul_le_mul_of_nonneg_right (by norm_num) (toll_ok _))

/-- All summands here have at least four merges and two distinct
destinations for the marked maximum. Signs are preserved. -/
def pending (s : Bag) := (cone s).filter fun t => coeff s t ≠ 0 ∧ ¬Safe s t

theorem pending_structure (hs : High 1 s) (ne : s ≠ 0) (m : t ∈ pending s) :
    card t + 4 ≤ card s ∧ peak s ∉ t ∧
    (¬Retains s t ∨ 2^(card s - card t) < |(coeff s t:ℝ)|) ∧
    ∃ a b r, 1 < a ∧ a < b ∧ t = peak s*a ::ₘ peak s*b ::ₘ r ∧
      up (s.erase (peak s)) (peak s*b ::ₘ a ::ₘ r) ∧
      up (s.erase (peak s)) (peak s*a ::ₘ b ::ₘ r) := by
  obtain ⟨_,k,no⟩ := Finset.mem_filter.mp m
  have sz : card t + 4 ≤ card s := by
    by_contra! u
    exact no (short_safe hs ne k (by omega))
  have d : ¬Ordinary s t := fun e => no (Or.inl e)
  unfold Ordinary at d
  have g := (reaches ne k).2
  rw [coeff,if_neg g] at k
  have hp := hs _ (top_mem ne)
  have hx : High 1 (s.erase (peak s)) := fun _ f => hs _ (mem_of_mem_erase f)
  refine ⟨sz,miss_mark hp hx (by rw [cons_erase (top_mem ne)];exact g.symm) k,?_,
    competing hp hx k (by rw [card_erase_of_mem (top_mem ne),Nat.pred_eq_sub_one];omega)⟩
  exact or_iff_not_imp_left.mpr fun l => lt_of_not_ge fun p => d ⟨not_not.mp l,p⟩

def residualSum (s : Bag) := ∑ t ∈ pending s, piece s t

lemma agree : residualSum = signed Safe := by
  funext s
  unfold residualSum pending signed
  apply Finset.sum_subset (by
    intro t m
    obtain ⟨u,_,d⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨u,d⟩)
  intro t m n
  obtain ⟨u,d⟩ := Finset.mem_filter.mp m
  have z : coeff s t = 0 := by_contra fun k => n (Finset.mem_filter.mpr ⟨u,k,d⟩)
  simp [piece,z]

def ListBound (k : ℕ) := ∀ l : State, l.Pairwise (· ≤ ·) →
  (∀ a ∈ l, 1<a) → 0<l.length → |mobiusTop l| ≤ (l.prod:ℤ)^k

lemma list_bound (k : ℕ) : ListBound k ↔
    ∀ s : Bag, High 1 s → s ≠ 0 → |mu s| ≤ (s.prod:ℝ)^k := by
  constructor
  · intro h s hs nz
    have e := h (line s) (pairwise_sort _ _) (fun a m => hs a
      (by simpa using (mem_coe.mpr m : a ∈ (line s : Bag)))) (by rw [len_line];exact card_pos.mpr nz)
    have g : (line s).prod = s.prod := by rw [←prod_coe,lined]
    rw [g] at e
    unfold mu value
    have u := (Int.cast_le (R:=ℝ)).mpr e
    rw [Int.cast_abs,Int.cast_pow,Int.cast_natCast] at u
    exact u
  intro h l hl ha hn
  have g := h (l:Bag) (fun a m => ha a (mem_coe.mp m)) (card_pos.mp (by simpa using hn))
  rw [mu,value,line_coe hl,prod_coe] at g
  apply (Int.cast_le (R:=ℝ)).mp
  rw [Int.cast_abs,Int.cast_pow,Int.cast_natCast]
  exact g

theorem reduction : (∃ k, ListBound k) ↔ Polynomial residualSum := by
  simp_rw [list_bound,agree]
  exact equivalent Safe safe_control

theorem sufficient (k : ℕ) (h : ∀ s : Bag, High 1 s → s ≠ 0 →
    |residualSum s| ≤ (s.prod:ℝ)^k) : ListBound (7+k) := by
  rw [agree] at h
  apply (list_bound _).mpr
  intro s hs nz
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans
    (transfer Safe safe_control k (fun s a b => Or.inr (h s a b)) hs nz)

#print axioms paid
#print axioms pending_structure
#print axioms reduction
#print axioms sufficient
end Reverse

end
end FactorPoset.Filter
