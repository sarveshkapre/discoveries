import SumRule
import Formula
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

variable {f : ℕ → ℕ} {n : ℕ}

def MultiplicativeOnPos (f : ℕ → ℕ) :=
  ∀ a b, 0 < a → 0 < b → f (a*b) = f a * f b

lemma mapped_one (hf : MultiplicativeOnPos f) (hx : High 1 x) (g : step x y) :
    step (map f x) (map f y) := by
  obtain ⟨a,b,s,rfl,rfl⟩ := g
  simp only [high_cons] at hx
  simp only [map_cons,hf a b (by omega) (by omega)]
  exact join _ _ _

lemma mapped_up (hf : MultiplicativeOnPos f) (hx : High 1 x) (g : up x y) :
    up (map f x) (map f y) := by
  induction g with
  | refl => exact .refl
  | tail hu h ih => exact ih.tail (mapped_one hf (high_mono hx hu) h)

lemma map_head (g : map f x = a ::ₘ y) : ∃ b r, x = b ::ₘ r ∧ f b = a ∧ map f r = y := by
  obtain ⟨b,hb,he,hr⟩ := (map_eq_cons _ _ _ _).mpr g
  exact ⟨b,_,(cons_erase hb).symm,he,hr⟩

lemma map_lift (hf : MultiplicativeOnPos f) (hx : High 1 x) (g : up (map f x) y) :
    ∃ z, up x z ∧ map f z = y := by
  generalize e : map f x = u at g
  induction g using Relation.ReflTransGen.head_induction_on generalizing x with
  | refl => exact ⟨_,.refl,e⟩
  | head h _ ih =>
    obtain ⟨a,b,r,rfl,rfl⟩ := h
    obtain ⟨i,s,rfl,rfl,eq⟩ := map_head e
    obtain ⟨j,t,rfl,rfl,rfl⟩ := map_head eq
    have g := (join i j t).reach
    have h := high_mono hx g
    simp only [high_cons] at hx
    obtain ⟨z,hz,eq⟩ := ih h (by rw [map_cons,hf i j (by omega) (by omega)])
    exact ⟨_,g.trans hz,eq⟩

lemma map_cancel (hin : Set.InjOn f {i | i ∣ n}) (ha : x.prod ∣ n) (hb : y.prod ∣ n)
    (e : map f x = map f y) : x = y := by
  induction x using Multiset.induction_on generalizing y with
  | empty => symm; simpa using e
  | cons a s ih =>
    rw [map_cons] at e
    obtain ⟨b,r,rfl,eq,g⟩ := map_head e.symm
    rw [prod_cons] at ha hb
    have p : b = a := hin ((dvd_mul_right _ _).trans hb) ((dvd_mul_right _ _).trans ha) eq
    rw [p,ih ((dvd_mul_left _ _).trans ha) ((dvd_mul_left _ _).trans hb) g.symm]

theorem value_map (hf : MultiplicativeOnPos f) (hin : Set.InjOn f {i | i ∣ x.prod})
    (hx : High 1 x) (hn : 0 < card x) : value (map f x) = value x := by
  apply sub_eq_zero.mp
  apply zeta_zero (fun y => value (map f y) - value y)
  intro z hz
  have h := high_mono hx hz
  have img : (cone z).image (map f) = cone (map f z) := by
    ext y
    simp only [Finset.mem_image,mem_cone]
    exact ⟨by rintro ⟨v,hv,rfl⟩;exact mapped_up hf h hv,map_lift hf h⟩
  have inj : Set.InjOn (map f) ↑(cone z) := by
    intro a ha b hb
    exact map_cancel hin (up_prod (hz.trans (mem_cone.mp ha))).symm.dvd
      (up_prod (hz.trans (mem_cone.mp hb))).symm.dvd
  by_cases sz : 2 ≤ card z
  · rw [Finset.sum_sub_distrib,←Finset.sum_image inj,img,cone_zero sz,
      cone_zero (by rw [card_map];exact sz),sub_self]
  apply Finset.sum_eq_zero
  intro y hy
  have ly := nonzero_up hn (hz.trans (mem_cone.mp hy))
  have le := up_card (mem_cone.mp hy)
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show card y = 1 by omega)
  change value (map f (a ::ₘ 0)) - value (a ::ₘ 0) = 0
  rw [map_cons,map_zero,singleton_value,singleton_value,sub_self]

#print axioms value_map
end
end FactorPoset.Filter
