import Slots
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Slots
variable {p q : ℕ} {S D E P : Finset ℕ}


def sign (D : Finset ℕ) : ℤ := (if D = ∅ then 1 else 0) - (-1 : ℤ)^D.card

lemma sign_sum (n : S.Nonempty) : ∑ D ∈ S.powerset, sign D = 1 := by
  have aux := Finset.prod_one_add (f:=fun (_ : ℕ) => (-1 : ℤ)) S
  simp only [Finset.prod_const,add_neg_cancel,zero_pow (Finset.card_ne_zero.mpr n)] at aux
  unfold sign
  rw [Finset.sum_sub_distrib,←aux,Finset.sum_ite_eq']
  simp

lemma marked_point (hw : w.Prime) {z : Bag} (hz : High 1 z) (m : w ∈ t) :
    ∑ y ∈ cone z, point t (w ::ₘ y) = if up (w ::ₘ z) t then 1 else 0 := by
  obtain ⟨s,rfl⟩ := exists_cons_of_mem m
  simp only [point,cons_inj_right,Finset.sum_ite_eq',mem_cone]
  exact if_congr ⟨fun v => stay v w,cancel_common hw.pos hz⟩ rfl rfl

lemma marked_pile (d : D ⊆ S) (ne : D ≠ ∅) (r : Bag) (w : ℕ) : w ∈ pile w S D r := by
  obtain ⟨p,m⟩ := Finset.nonempty_iff_ne_empty.mpr ne
  unfold pile
  apply mem_add.mpr
  left
  exact mem_sum.mpr ⟨p,d m,by simp [m]⟩

def formula (w : ℕ) (S : Finset ℕ) (r z : Bag) : ℤ :=
  ∑ D ∈ S.powerset, sign D * point (pile w S D r) (w ::ₘ z)

theorem row_formula (hw : w.Prime) (hs : Suitable w S) (hr : Below w r) (rh : High 1 r)
    (hx : High 1 x) : Krow w (pile w S ∅ r) x = formula w S r x := by
  apply identify_Krow w _ x (formula w S r)
  intro z hz
  have hv := high_mono hx hz
  let M := S.filter fun p => w*p ∉ w ::ₘ z
  unfold formula
  rw [Finset.sum_comm]
  have f : ∀ D ∈ S.powerset,
      (∑ y ∈ cone z, sign D * point (pile w S D r) (w ::ₘ y)) =
      if up (w ::ₘ z) (pile w S ∅ r) ∧ D ⊆ M then sign D else 0 := by
    intro D md
    have d := Finset.mem_powerset.mp md
    by_cases ne : D = ∅
    · simp [ne,sign]
    have e : up (w ::ₘ z) (pile w S D r) ↔ up (w ::ₘ z) (pile w S ∅ r) ∧ D ⊆ M := by
      constructor
      · intro u
        refine ⟨u.trans (pile_mono _ _ _ _),?_⟩
        exact fun p m => Finset.mem_filter.mpr ⟨d m,blocked hw hs hr rh (hs p (d m)).1 m u⟩
      · rintro ⟨u,v⟩
        exact expand_missing hw hs (high_cons.mpr ⟨hw.one_lt,hv⟩) u
          (fun _ _ m => (Finset.mem_filter.mp (v m)).2)
    rw [←Finset.mul_sum,marked_point hw hv (marked_pile d ne r w),if_congr e rfl rfl]
    split <;> simp
  rw [Finset.sum_congr rfl f]
  by_cases e : up (w ::ₘ z) (pile w S ∅ r)
  · have non : M.Nonempty := by
      obtain ⟨p,m,b⟩ := at_least_one hw hs hr rh hv e
      exact ⟨p,Finset.mem_filter.mpr ⟨m,b⟩⟩
    have same : S.powerset.filter (fun D => D ⊆ M) = M.powerset := by
      ext D
      rw [Finset.mem_filter,Finset.mem_powerset,Finset.mem_powerset]
      exact and_iff_right_of_imp fun h => h.trans (Finset.filter_subset _ _)
    simp only [e,true_and,if_true,←Finset.sum_filter,same,sign_sum non]
  simp [e]

#print axioms row_formula
end Slots

end
end FactorPoset.Filter
