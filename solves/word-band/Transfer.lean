import Square
import Alternatives

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

lemma contains_prime {p : ℕ} (hp : p.Prime) (h : p ∣ x.prod) :
    ∃ a r, x = a ::ₘ r ∧ p ∣ a := by
  induction x using Multiset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using h)).elim
  | cons a x ih =>
    rw [prod_cons] at h
    rcases hp.dvd_mul.mp h with g|g
    · exact ⟨a,x,rfl,g⟩
    obtain ⟨b,r,rfl,hb⟩ := ih g
    exact ⟨b,a ::ₘ r,cons_swap ..,hb⟩

lemma only_prime {p : ℕ} (hp : p.Prime) (hd : Squarefree d)
    (pw : ¬ p ∣ w) (he : x.prod = w*d) (pa : p ∣ a) (hx : x = a ::ₘ r) :
    ¬ p ∣ (w ::ₘ r).prod := by
  rw [prod_cons]
  intro h
  have pr := (hp.dvd_mul.mp h).resolve_left pw
  rw [hx,prod_cons] at he
  have div : p*p ∣ w*d := he ▸ mul_dvd_mul pa pr
  have dv : p*p ∣ d := ((hp.coprime_iff_not_dvd.mpr pw).mul_left
    (hp.coprime_iff_not_dvd.mpr pw)).dvd_of_dvd_mul_left div
  exact hp.ne_one (Nat.isUnit_iff.mp (hd p dv))

lemma order_swap (ha : a ∉ r) (hw : w ∉ r) :
    (w ::ₘ r).countPerms = (a ::ₘ r).countPerms := by
  have h1 := count_head (mem_cons_self w r)
  have h2 := count_head (mem_cons_self a r)
  simp [count_eq_zero_of_notMem hw,count_eq_zero_of_notMem ha] at h1 h2
  exact h1.symm.trans h2

theorem uncovered (hw : 1 < w) (hx : High 1 x) (h : w ∉ x)
    (he : x.prod = w*d) (hd : Squarefree d) (hc : ¬ Covered w d) :
    value (w ::ₘ x) = (-1:ℤ)^card x * (x.countPerms:ℤ) := by
  unfold Covered at hc
  push Not at hc
  obtain ⟨p,hp,pd,pw⟩ := hc
  obtain ⟨a,r,rfl,pa⟩ := contains_prime hp (show p ∣ x.prod by rw [he];exact dvd_mul_of_dvd_right pd w)
  have ha := only_prime hp hd pw he pa rfl
  have miss : a ∉ w ::ₘ r := fun m => ha (pa.trans (dvd_prod m))
  have no : a ∉ r := fun m => miss (mem_cons_of_mem m)
  have nw : w ∉ r := fun m => h (mem_cons_of_mem m)
  rw [high_cons] at hx
  rw [cons_swap w,guarded_value hx.1 (high_cons.mpr ⟨hw,hx.2⟩)
    (.inl fun dv => ha (pa.trans dv)),order_swap no nw,card_cons,card_cons]

lemma enlarged (hw : 1 < w) (ha : 1 < a) (he : (a ::ₘ r).prod = w*d)
    (hd : Squarefree d) : ¬ w*a ∣ r.prod := by
  rintro ⟨k,hk⟩
  have e : a*a ∣ d := by
    refine ⟨k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < w by omega)
    rw [←he,prod_cons,hk]
    ring
  exact (ne_of_gt ha) (Nat.isUnit_iff.mp (hd a e))

#print axioms uncovered
end
end FactorPoset.Filter
