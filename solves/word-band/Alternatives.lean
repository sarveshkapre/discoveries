import Indicator

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

def Covered (w d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p ∣ w

lemma remaining_free (hc : Covered w d) (ha : 1 < a) (hd : d = a * (b * r.prod))
    (cop : a.Coprime (b*r.prod)) : Free w r := by
  obtain ⟨p,hp,pa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have pw := hc p hp (pa.trans (hd ▸ dvd_mul_right a (b*r.prod)))
  intro c hm h
  have dv := (((pw.trans h).trans (dvd_prod hm)).trans (dvd_mul_left r.prod b))
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes cop pa dv)

lemma single_path (hw : 1 < w) (h : w ∉ w*a ::ₘ r) (hf : Free w r) :
    up (w ::ₘ z) (w*a ::ₘ r) ↔ up z (a ::ₘ r) := by
  refine ⟨fun u => ?_,fun g => (stay g w).tail (join _ _ _)⟩
  rcases peel u with ⟨_,_,e⟩ | ⟨c,s,g,e⟩
  · exact (h (by rw [e];simp)).elim
  rcases cons_eq_cons.mp e with ⟨hprod,rfl⟩ | ⟨_,t,rfl,_⟩
  · rwa [Nat.eq_of_mul_eq_mul_left (show 0 < w by omega) hprod]
  · exact (hf _ (mem_cons_self _ _) (dvd_mul_right w c)).elim

lemma double_path (hw : 1 < w) (h : w ∉ w*a ::ₘ w*b ::ₘ r) (hf : Free w r) :
    up (w ::ₘ z) (w*a ::ₘ w*b ::ₘ r) ↔
      up z (a ::ₘ w*b ::ₘ r) ∨ up z (b ::ₘ w*a ::ₘ r) := by
  constructor
  · intro u
    rcases peel u with ⟨_,_,e⟩ | ⟨c,s,g,e⟩
    · exact (h (by rw [e];simp)).elim
    rcases cons_eq_cons.mp e with ⟨hprod,rfl⟩ | ⟨_,t,he,rfl⟩
    · left; rwa [Nat.eq_of_mul_eq_mul_left (show 0 < w by omega) hprod]
    rcases cons_eq_cons.mp he with ⟨hprod,rfl⟩ | ⟨_,s,rfl,_⟩
    · right; rwa [Nat.eq_of_mul_eq_mul_left (show 0 < w by omega) hprod]
    · exact (hf _ (mem_cons_self _ _) (dvd_mul_right w c)).elim
  · rintro (g|g)
    · exact (stay g w).tail (join _ _ _)
    · rw [cons_swap (w*a)]
      exact (stay g w).tail (join _ _ _)

lemma separate (hw : 1 < w) (ha : 1 < a) (cop : a.Coprime (b*r.prod)) :
    a ::ₘ w*b ::ₘ r ≠ b ::ₘ w*a ::ₘ r := by
  intro g
  have e : a ::ₘ w*b ::ₘ (0 : Bag) = b ::ₘ w*a ::ₘ 0 := by
    apply add_right_cancel (b:=r)
    simpa only [cons_add,zero_add] using g
  have h : a ∈ b ::ₘ w*a ::ₘ (0 : Bag) := by rw [←e]; simp
  simp only [mem_cons,notMem_zero,or_false] at h
  rcases h with rfl|he
  · have := cop.eq_one_of_dvd (dvd_mul_right _ _)
    omega
  · have := grow ha hw
    rw [mul_comm] at he
    omega
end
end FactorPoset.Filter
