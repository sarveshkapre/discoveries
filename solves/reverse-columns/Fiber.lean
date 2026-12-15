import Alternatives

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

def Represents (w : ℕ) (x t : Bag) (g : Bag → ℤ) : Prop :=
  (∀ z, up x z → ∑ y ∈ cone z, g y = if up (w ::ₘ z) t then 1 else 0) ∧
  g x = if t ∈ fan w x then 1 else 0

lemma two_points (hw : 1 < w) (hx : High 1 x) (h : w ∉ x) (ha : 1 < a)
    (ht : w ∉ w*a ::ₘ w*b ::ₘ r) (hf : Free w r) (cop : a.Coprime (b*r.prod))
    (u : up (w ::ₘ x) (w*a ::ₘ w*b ::ₘ r)) :
    ∃ g, Represents w x (w*a ::ₘ w*b ::ₘ r) g := by
  let A := a ::ₘ w*b ::ₘ r
  let B := b ::ₘ w*a ::ₘ r
  let C := w ::ₘ a ::ₘ b ::ₘ r
  refine ⟨fun y => point A y + point B y - point C y, ?_, ?_⟩
  · intro z hz
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,point_sum,point_sum,point_sum,
      if_congr (double_path hw ht hf) rfl rfl,
      if_congr (overlap hw (high_mono hx hz) cop).symm rfl rfl]
    unfold A B
    split_ifs <;> first | decide | tauto
  · have ne : x ≠ C := fun e => h (by rw [e]; simp [C])
    have e : card x = card (w*a ::ₘ w*b ::ₘ r) ↔ x = A ∨ x = B := by
      constructor
      · intro hc
        rcases (double_path hw ht hf).mp u with hu|hu
        · left; exact up_same hu (by simp only [A,card_cons] at hc ⊢;omega)
        · right; exact up_same hu (by simp only [B,card_cons] at hc ⊢;omega)
      · rintro (rfl|rfl) <;> simp [A,B]
    have diff : A ≠ B := separate hw ha cop
    rw [if_congr ((fan_bare hx ht u).trans e) rfl rfl]
    simp only [point, if_neg ne,sub_zero]
    split_ifs <;> first | decide | grind

theorem fiber (hw : 1 < w) (hx : High 1 x) (h : w ∉ x)
    (he : x.prod = w*d) (hd : Squarefree d) (hc : Covered w d)
    (u : up (w ::ₘ x) t) : ∃ g, Represents w x t g := by
  by_cases ht : w ∈ t
  · obtain ⟨r,rfl⟩ := exists_cons_of_mem ht
    refine ⟨point r,?_,?_⟩
    · intro z hz
      rw [point_sum]
      exact if_congr ⟨fun h => stay h _,cancel_common (by omega) (high_mono hx hz)⟩ rfl rfl
    · exact if_congr (fan_marked hw hx h).symm rfl rfl
  rcases peel u with ⟨_,_,rfl⟩ | ⟨a,s,hu,rfl⟩
  · exact (ht (by simp)).elim
  have ha := (high_cons.mp (high_mono hx hu)).1
  by_cases hs : Free w s
  · refine ⟨point (a ::ₘ s),?_,?_⟩
    · intro z _
      rw [point_sum]
      exact if_congr (single_path hw ht hs).symm rfl rfl
    · have e : card x = card (w*a ::ₘ s) ↔ x = a ::ₘ s := by
        refine ⟨fun he => up_same hu (by simp at he ⊢;omega),?_⟩
        rintro rfl; simp
      exact if_congr ((fan_bare hx ht u).trans e).symm rfl rfl
  unfold Free at hs
  push Not at hs
  obtain ⟨c,hm,b,rfl⟩ := hs
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hm
  have eq : d = a * (b * r.prod) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < w by omega)
    rw [←he,up_prod hu,prod_cons,prod_cons]
    ring
  have cop := Nat.coprime_of_squarefree_mul (eq ▸ hd : Squarefree (a * (b * r.prod)))
  exact two_points hw hx h ha ht (remaining_free hc ha eq cop) cop u

#print axioms fiber
end
end FactorPoset.Filter
