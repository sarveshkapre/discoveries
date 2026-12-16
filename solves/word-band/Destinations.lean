import Invert

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

def pivot (p w : ℕ) : Bag := w*p ::ₘ w*p^2 ::ₘ 0

lemma cube_pair (hp : p.Prime) (ha : 1 < a) (hb : 1 < b) (hr : High 1 r)
    (he : p^3 = a*(b*r.prod)) (ne : a ≠ b) :
    (w*a ::ₘ w*b ::ₘ r) = pivot p w := by
  have ad : a ∣ p^3 := ⟨_,he⟩
  have bd : b ∣ p^3 := ⟨a*r.prod,by rw [he,mul_left_comm]⟩
  have rd : r.prod ∣ p^3 := ⟨a*b,by rw [he];ring⟩
  obtain ⟨i,hi,ea⟩ := (Nat.dvd_prime_pow hp).mp ad
  obtain ⟨j,hj,eb⟩ := (Nat.dvd_prime_pow hp).mp bd
  obtain ⟨k,hk,er⟩ := (Nat.dvd_prime_pow hp).mp rd
  have ni : i ≠ 0 := fun e => by rw [e,pow_zero] at ea;omega
  have nj : j ≠ 0 := fun e => by rw [e,pow_zero] at eb;omega
  have neq : i ≠ j := fun e => ne (by rw [ea,e,eb])
  rw [ea,eb,er,←pow_add,←pow_add] at he
  have eq : 3 = i+(j+k) := Nat.pow_right_injective hp.one_lt he
  have ez := one_factor hr (by rw [er,show k=0 by omega,pow_zero])
  rw [ez,ea,eb]
  rcases (show i=1 ∧ j=2 ∨ i=2 ∧ j=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [pow_one];rfl
  · rw [pow_one,cons_swap];rfl

lemma single_destination (hw : 1 < w) (ht : w ∉ w*a ::ₘ s)
    (only : ∀ b, w*b ∈ s → a = b) :
    up (w ::ₘ z) (w*a ::ₘ s) ↔ up z (a ::ₘ s) := by
  refine ⟨fun u => ?_,fun g => (stay g w).tail (join _ _ _)⟩
  rcases peel u with ⟨_,_,e⟩ | ⟨b,y,g,e⟩
  · exact (ht (by rw [e];simp)).elim
  have eq : a = b := by
    rcases cons_eq_cons.mp e with ⟨he,_⟩|⟨_,r,rfl,_⟩
    · exact Nat.eq_of_mul_eq_mul_left (by omega) he
    exact only b (mem_cons_self _ _)
  subst b
  rwa [(cons_inj_right _).mp e]

lemma ordinary (hw : 1<w) (hx : High 1 x) (h : w ∉ x) (hp : p.Prime)
    (he : x.prod = w*p^3) (htp : t ≠ pivot p w)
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
  have hs := high_mono hx hu
  have only : ∀ b, w*b ∈ s → a = b := by
    intro b hm
    obtain ⟨r,rfl⟩ := exists_cons_of_mem hm
    simp only [high_cons] at hs
    have hb : 1<b := by
      by_contra! le
      interval_cases b
      · simp at hs
      · exact ht (by simp)
    have e : p^3 = a*(b*r.prod) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < w by omega)
      rw [←he,up_prod hu,prod_cons,prod_cons];ring
    by_contra ne
    exact htp (cube_pair hp hs.1 hb hs.2.2 e ne)
  refine ⟨point (a ::ₘ s),?_,?_⟩
  · intro z _
    rw [point_sum]
    exact if_congr (single_destination hw ht only).symm rfl rfl
  · have e : card x = card (w*a ::ₘ s) ↔ x = a ::ₘ s := by
      refine ⟨fun he => up_same hu (by simp at he ⊢;omega),?_⟩
      rintro rfl; simp
    exact if_congr ((fan_bare hx ht u).trans e).symm rfl rfl

#print axioms ordinary
end
end FactorPoset.Filter
