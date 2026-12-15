import IntervalCount

namespace IntervalLCM
open Finset

theorem valuation_layers {p z b : ℕ} (hp : p.Prime) (hz : z ≠ 0) (hb : z ≤ b) :
    z.factorization p = ∑ j ∈ Ico 1 b, if p^j ∣ z then 1 else 0 := by
  rw [← card_filter]
  have hf : (Ico 1 b).filter (fun j => p^j ∣ z) = Ico 1 (z.factorization p + 1) := by
    ext j
    rw [mem_filter,mem_Ico,mem_Ico,hp.pow_dvd_iff_le_factorization hz]
    have h := Nat.factorization_lt p hz
    omega
  rw [hf,Nat.card_Ico]
  omega

theorem product_layers {p b : ℕ} {U : Finset ℕ} (hp : p.Prime)
    (hs : ∀ y ∈ U, 0 < y ∧ y ≤ b) :
    (∏ y ∈ U, y).factorization p = ∑ j ∈ Ico 1 b, hits U (p^j) := by
  rw [Nat.factorization_prod_apply (fun y hy => (hs y hy).1.ne')]
  calc
    _ = ∑ y ∈ U, ∑ j ∈ Ico 1 b, if p^j ∣ y then 1 else 0 :=
      sum_congr rfl fun y hy => valuation_layers hp (hs y hy).1.ne' (hs y hy).2
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (card_filter (fun y => p^j ∣ y) U).symm

theorem one_layer {p j a w C : ℕ} {U : Finset ℕ} (ha : a ≤ w)
    (hC : ∀ y ∈ U, y ∣ C)
    (hc : hits U (p^j) + a/(p^j) ≤ w/(p^j)+1) :
    hits U (p^j) + a/(p^j) ≤ w/(p^j) + if p^j ∣ C then 1 else 0 := by
  split
  · exact hc
  · rename_i hn
    have hz : hits U (p^j) = 0 := by
      by_contra! h
      obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      obtain ⟨h1,h2⟩ := mem_filter.mp hy
      exact hn (dvd_trans h2 (hC y h1))
    rw [hz,zero_add,add_zero]
    exact Nat.div_le_div_right ha

/-- An arbitrary set of positive integers with the indicated bounds
on its counts of multiples. Taking C equal to an interval LCM gives
the factorial improvement used in the large range. -/
theorem product_divides {a w m C : ℕ} {U : Finset ℕ}
    (ha : a ≤ w) (h₀ : 0 < C) (hs : ∀ y ∈ U, 0 < y ∧ y ≤ m)
    (hC : ∀ y ∈ U, y ∣ C)
    (hc : ∀ q > 0, hits U q + a/q ≤ w/q+1) :
    (∏ y ∈ U, y) * a.factorial ∣ w.factorial * C := by
  let b := m + C + w + 1
  have nz : (∏ y ∈ U, y) ≠ 0 := (prod_pos fun y hy => (hs y hy).1).ne'
  have hn := (Nat.factorial_pos a).ne'
  have hw := (Nat.factorial_pos w).ne'
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero nz hn) (mul_ne_zero hw h₀.ne')).mp
  intro p
  by_cases hp : p.Prime
  · have h1 : Nat.log p a < b := by have := Nat.log_le_self p a; unfold b; omega
    have h2 : Nat.log p w < b := by have := Nat.log_le_self p w; unfold b; omega
    have h3 : ∀ y ∈ U, 0 < y ∧ y ≤ b := by
      intro y hy
      have := hs y hy
      unfold b
      omega
    rw [Nat.factorization_mul nz hn,Nat.factorization_mul hw h₀.ne',
      Finsupp.add_apply,Finsupp.add_apply,product_layers hp h3,
      Nat.factorization_factorial hp h1,Nat.factorization_factorial hp h2,
      valuation_layers hp h₀.ne' (show C ≤ b by unfold b;omega),
      ← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun j _ => one_layer ha hC (hc _ (pow_pos hp.pos j))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end IntervalLCM
#print axioms IntervalLCM.valuation_layers
#print axioms IntervalLCM.product_divides
