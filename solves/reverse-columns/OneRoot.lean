import Columns
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def covers (n : ℕ) (A : Finset Bag) :=
  ∀ s : Bag, High 1 s → s.prod = n → 2 ≤ card s → s ∈ A

/-- The combined weight of all strict refinements of one root is at
most one third of its own weight. The finite cover may overcount. -/
theorem one_root (n : ℕ) : ∃ A, covers n A ∧ total A ≤ mass n / 12 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have get : ∀ p : ↥(splits n), ∃ B : Finset Bag,
        (∀ t : Bag, High 1 t → t.prod = p.val.2 → t ≠ 0 → t ∈ B) ∧
          total B ≤ mass p.val.2 / 3 := by
      intro p
      have lt := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.property).1).2).2
      obtain ⟨A,cv,cost⟩ := ih _ lt
      refine ⟨insert (p.val.2 ::ₘ 0) A,?_,(plus_one _ _).trans ?_⟩
      · intro t ht e ne
        by_cases h : 2 ≤ card t
        · exact Finset.mem_insert_of_mem (cv t ht e h)
        obtain ⟨a,m⟩ := card_pos_iff_exists_mem.mp (card_pos.mpr ne)
        obtain ⟨r,rfl⟩ := exists_cons_of_mem m
        have z : r = 0 := card_eq_zero.mp (by rw [card_cons] at h;omega)
        simp [z] at e
        simp [z,e]
      rw [lone];linarith
    choose V hv using get
    let U := fun p : ↥(splits n) => (V p).image (Multiset.cons p.val.1)
    refine ⟨(splits n).attach.biUnion U,?_,?_⟩
    · intro s hs eq l
      obtain ⟨a,m⟩ := card_pos_iff_exists_mem.mp (show 0<card s by omega)
      obtain ⟨t,rfl⟩ := exists_cons_of_mem m
      obtain ⟨ha,ht⟩ := high_cons.mp hs
      have nt : t ≠ 0 := card_pos.mp (by rw [card_cons] at l;omega)
      let p : ↥(splits n) := ⟨(a,t.prod),criteria.mpr ⟨ha,greater ht nt,by simpa using eq⟩⟩
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_attach _ _,
        Finset.mem_image.mpr ⟨t,(hv p).1 t ht rfl nt,rfl⟩⟩
    calc
      _ ≤ ∑ p ∈ (splits n).attach, total (U p) := combination _ _
      _ ≤ ∑ p ∈ (splits n).attach, mass p.val.1 * mass p.val.2 / 12 := by
        apply Finset.sum_le_sum
        intro p _
        apply le_trans (mapped _ _)
        simp only [lcons,←Finset.mul_sum]
        have h := mul_le_mul_of_nonneg_left (hv p).2 (Tree.nonneg p.val.1)
        unfold total at h
        linarith
      _ ≤ _ := by
        rw [←Finset.sum_div,Finset.sum_attach (f:=fun p : ℕ × ℕ => mass p.1 * mass p.2)]
        exact div_le_div_of_nonneg_right (branches n) (by norm_num)

#print axioms one_root
end Reverse

end
end FactorPoset.Filter
