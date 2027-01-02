import Sharing.Star.Charge

/-! # A potential on the unexposed old packets

Take the maximum entropy gain at each size, rather than averaging over
orders. The maximizing sets need not be nested.
-/
namespace StarPrefix
open Finset CsirmazAudit
noncomputable section
variable {P : Type} [DecidableEq P] {D : FiniteScheme P}
  {B U Q L : Finset P} {d : ℕ} {t : ℝ}

open scoped Classical

/-- Greatest conditional entropy of i distinct members of U, given B.
We only use the fallback when naming the function outside its range. -/
def peak (D : FiniteScheme P) (B U : Finset P) (i : ℕ) :=
  if h : i ≤ #U then (U.powersetCard i).sup' (powersetCard_nonempty.mpr h)
    (fun L ↦ gain D L B) else 0

theorem attains (D : FiniteScheme P) (B : Finset P) {i : ℕ} (h : i ≤ #U) :
    ∃ L ⊆ U, #L = i ∧ peak D B U i = gain D L B := by
  rw [peak,dif_pos h]
  obtain ⟨L,hL,eq⟩ := exists_mem_eq_sup' (powersetCard_nonempty.mpr h) (fun L ↦ gain D L B)
  exact ⟨L,(mem_powersetCard.mp hL).1,(mem_powersetCard.mp hL).2,eq⟩

theorem le_peak (D : FiniteScheme P) (B : Finset P) (s : L ⊆ U) :
    gain D L B ≤ peak D B U #L := by
  rw [peak,dif_pos (card_le_card s)]
  exact le_sup' (fun L ↦ gain D L B) (mem_powersetCard.mpr ⟨s,rfl⟩)

@[simp] theorem peak_zero (D : FiniteScheme P) (B U : Finset P) : peak D B U 0 = 0 := by
  obtain ⟨L,_,h,u⟩ := attains D B (Nat.zero_le #U)
  simp [u,card_eq_zero.mp h,gain]

/-- Prefixing a to the best i-set gives a candidate at size i+1. -/
theorem prefix_best (D : FiniteScheme P) (B : Finset P) {i : ℕ} {a : P} (m : a ∈ U)
    (h : i < #U) :
    peak D (insert a B) (U.erase a) i + inc D a B ≤ peak D B U (i+1) := by
  obtain ⟨L,s,k,u⟩ := attains D (insert a B) (show i ≤ #(U.erase a) by
    rw [card_erase_of_mem m]; omega)
  have na : a ∉ L := fun x ↦ notMem_erase _ _ (s x)
  have z := le_peak D B (insert_subset m (s.trans (erase_subset _ _)))
  rw [card_insert_of_notMem na,k] at z
  rw [u]
  unfold gain inc at *
  rw [insert_union] at z
  rw [union_insert,sub_add_sub_cancel]
  exact z

def potential (D : FiniteScheme P) (B U : Finset P) (d : ℕ) :=
  ∑ i ∈ range d, peak D B U i

theorem one_step (D : FiniteScheme P) (B : Finset P) {a : P} (m : a ∈ U) (h : d ≤ #U) :
    potential D (insert a B) (U.erase a) d + d * inc D a B ≤
      potential D B U d + peak D B U d := by
  have z := sum_le_sum (s:=range d) fun i hi ↦
    prefix_best D B m ((mem_range.mp hi).trans_le h)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at z
  have eq := (sum_range_succ' (peak D B U) d).symm.trans (sum_range_succ (peak D B U) d)
  rw [peak_zero,add_zero] at eq
  exact z.trans_eq eq

end
end StarPrefix
