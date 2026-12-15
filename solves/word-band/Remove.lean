import Peak
import Transfer

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

/-- The leftover multiplier d carries unused parts of factors already removed. -/
lemma extract_entry (hp : p.Prime) (hx : 0<card x) (he : d*x.prod = w*p^(i+1)) :
    ∃ (a e : ℕ) (r : Bag), x = a ::ₘ r ∧ e*r.prod = w*p^i := by
  have dv : p ∣ d*x.prod := by rw [he,pow_succ,←mul_assoc];exact dvd_mul_left ..
  obtain ⟨a,r,er,ha⟩ : ∃ (a : ℕ) (r : Bag), x = a ::ₘ r ∧ p ∣ d*a := by
    rcases hp.dvd_mul.mp dv with u|u
    · obtain ⟨a,ha⟩ := card_pos_iff_exists_mem.mp hx
      obtain ⟨r,rfl⟩ := exists_cons_of_mem ha
      exact ⟨a,r,rfl,dvd_mul_of_dvd_left u a⟩
    obtain ⟨a,r,rfl,ha⟩ := contains_prime hp u
    exact ⟨a,r,rfl,dvd_mul_of_dvd_right ha d⟩
  obtain ⟨e,ee⟩ := ha
  refine ⟨a,e,r,er,?_⟩
  rw [er,prod_cons,←mul_assoc,ee] at he
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  rw [←mul_assoc,he,pow_succ]
  ring

lemma insertion (a : ℕ) (x : Bag) :
    (a ::ₘ x).countPerms ≤ (card x+1)*x.countPerms := by
  have h := count_head (mem_cons_self a x)
  rw [erase_cons_head,card_cons,count_cons_self] at h
  rw [h]
  exact Nat.le_mul_of_pos_right _ (by omega)

lemma deletion (a : ℕ) (x : Bag) :
    x.countPerms ≤ (a ::ₘ x).countPerms := by
  have h := count_head (mem_cons_self a x)
  rw [erase_cons_head] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0<card (a ::ₘ x) by simp)
  rw [h,mul_comm]
  exact Nat.mul_le_mul_right _ (count_le_card ..)

theorem remove_three (hx : High 1 x) (hw : 1<w) (hp : p.Prime)
    (he : x.prod = w*p^3) : x.countPerms < 7*w^2 := by
  by_cases h : 3 ≤ card x
  · obtain ⟨a,d,y,rfl,ey⟩ := extract_entry (d:=1) (i:=2) hp (show 0<card x by omega)
      (by rw [one_mul,he])
    rw [card_cons] at h
    obtain ⟨b,e,z,rfl,ez⟩ := extract_entry (x:=y) (i:=1) hp (by omega) ey
    rw [card_cons] at h
    obtain ⟨c,f,r,rfl,er⟩ := extract_entry (x:=z) (i:=0) hp (by omega) ez
    rw [pow_zero,mul_one] at er
    have le := Nat.le_of_dvd (show 0<w by omega) (show r.prod ∣ w from ⟨f,by rw [←er,mul_comm]⟩)
    have hr := (high_cons.mp (high_cons.mp (high_cons.mp hx).2).2).2
    calc
      _ ≤ _ := insertion a _
      _ ≤ _ := Nat.mul_le_mul_left _ (insertion b _)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (insertion c _))
      _ = (card r+3)*(card r+2)*(card r+1)*r.countPerms := by rw [card_cons,card_cons];ring
      _ < _ := three_slots hr
      _ ≤ _ := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left le 2)
  have small : x.countPerms ≤ 2 := by
    have hn : x ≠ 0 := by
      intro e; rw [e,prod_zero] at he
      have := hw.trans (grow hw (one_lt_pow₀ hp.one_lt (by decide : 3≠0)))
      omega
    obtain ⟨a,ha⟩ := exists_mem_of_ne_zero hn
    obtain ⟨r,rfl⟩ := exists_cons_of_mem ha
    rw [card_cons] at h
    have le : r.countPerms ≤ 1 := by
      by_cases e : r=0
      · simp [e]
      have := card_pos.mpr e
      obtain ⟨b,hb⟩ := card_eq_one.mp (show card r=1 by omega)
      rw [hb]
      change (b ::ₘ (0:Bag)).countPerms ≤ 1
      rw [words_fresh (notMem_zero _)]
      simp
    exact (insertion a r).trans (by nlinarith)
  nlinarith

#print axioms remove_three
end
end FactorPoset.Filter
