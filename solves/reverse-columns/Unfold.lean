import Decoder
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Bundles
variable {p q : ℕ} {S D E P : Finset ℕ}


lemma add_large (w : ℕ) (s t : Bag) : large w (s+t) = large w s + large w t :=
  filter_add _ _ _

lemma plus (w : ℕ) (s : Bag) : small w s + large w s = s := by
  induction s using Multiset.induction_on with
  | empty => simp [small,large]
  | cons a s ih =>
    by_cases h : a ≤ w
    · simp [small,large,h,h.not_gt] at ih ⊢;exact ih
    simp [small,large,h,lt_of_not_ge h] at ih ⊢;exact ih

lemma sm_exp (w : ℕ) (s : Bag) : expand w (small w s) = small w s :=
  (plain (fun _ m => (mem_filter.mp m).2)).1

lemma lg_le (w : ℕ) (s : Bag) : large w s ≤ s := filter_le _ _

lemma link {d' : Bag} (ex : expand w s = expand w t) (e : large w s + d' = large w t) :
    s + d' = t + expand w d' := by
  have p : small w s = small w t + expand w d' := by
    have f : ∀ u : Bag, expand w u = small w u + expand w (large w u) := fun u => by
      conv_lhs => rw [←plus w u,exp_add,sm_exp]
    rw [f s,f t,←e,exp_add,add_comm (expand w (large w s)),←add_assoc] at ex
    exact add_right_cancel ex
  calc
    _ = (small w s + large w s) + d' := by rw [plus]
    _ = small w t + (large w s + d') + expand w d' := by rw [p];ac_rfl
    _ = _ := by rw [e,plus]

lemma rejoin (h : High w s) (d : ∀ a ∈ s, w ∣ a) :
    up (expand w s) s := by
  induction s using Multiset.induction_on with
  | empty => simp [expand];exact .refl
  | cons a s ih =>
    rw [exp_big (high_cons.mp h).1]
    have u := ih (high_cons.mp h).2 (fun b m => d b (by simp [m]))
    have e := (stay (stay u (a/w)) w).tail (join _ _ _)
    rwa [Nat.mul_div_cancel' (d a (by simp))] at e

lemma gen_reach (v : Valid w t)
    (ex : expand w s = expand w t) (le : large w s ≤ large w t) : up s t := by
  obtain ⟨d,e⟩ := Multiset.le_iff_exists_add.mp le
  have l : d ≤ t := by
    apply le_trans _ (lg_le w t)
    rw [e];exact le_add_self
  obtain ⟨r,rfl⟩ := Multiset.le_iff_exists_add.mp l
  have h := link ex e.symm
  rw [add_comm d r,add_right_comm r d] at h
  have g := add_right_cancel h
  have q : d ≤ large w (d+r) := by rw [e];exact le_add_self
  have f := rejoin (show High w d from fun a m => (mem_filter.mp (mem_of_le q m)).2)
    (fun a m => v a (mem_of_le q m))
  rw [g,add_comm r]
  exact extend f r

def splitAt (w : ℕ) (t d : Bag) := t-d + expand w d

lemma split_data (hw : 1 < w) (top : Below (w*w) t) (v : Valid w t)
    {d : Bag} (m : d ≤ large w t) :
    expand w (splitAt w t d) = expand w t ∧
    large w (splitAt w t d) + d = large w t ∧ up (splitAt w t d) t := by
  have le := m.trans (lg_le w t)
  have big : High w d := fun _ h => (mem_filter.mp (mem_of_le m h)).2
  have flat : ∀ a ∈ expand w d, a ≤ w := by
    intro a ha
    obtain ⟨b,hb,h⟩ := mem_bind.mp ha
    have l := top b (mem_of_le le hb)
    have e : b/w < w := (Nat.div_lt_iff_lt_mul (by omega)).mpr l
    simp [unpack,big b hb] at h
    omega
  have ex : expand w (splitAt w t d) = expand w t := by
    rw [splitAt,exp_add,(plain flat).1,←exp_add,Multiset.sub_add_cancel le]
  have eq : large w (splitAt w t d) + d = large w t := by
    have id : large w d = d := filter_eq_self.mpr big
    rw [splitAt,add_large,(plain flat).2.1,add_zero]
    conv_lhs => rhs; rw [←id]
    rw [←add_large,Multiset.sub_add_cancel le]
  exact ⟨ex,eq,gen_reach v ex (by rw [←eq];exact le_self_add)⟩
#print axioms split_data
end Bundles

end
end FactorPoset.Filter
