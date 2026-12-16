import ProductStrip

namespace IntervalLCM
open Finset

theorem lcm_layer {n k p j : ℕ} (hp : p.Prime) (hj : 0 < j) :
    (if p^j ∣ M n k then 1 else 0) + k/(p^j) ≤
      (if p^j ∣ M 0 k then 1 else 0) + hits (terms n k) (p^j) := by
  have hpos := pow_pos hp.pos j
  have lo := (bounds_hits n k hpos).1
  by_cases hd : p^j ∣ M n k
  · rw [ite_eq_left hd]
    by_cases hs : p^j ≤ k
    · have hk : p^j ∣ M 0 k := term_dvd (mem_Ioc.mpr ⟨hpos,by simpa using hs⟩)
      rw [ite_eq_left hk]
      omega
    · have hz : k/(p^j)=0 := Nat.div_eq_of_lt (by omega)
      obtain ⟨y,hy,hdv⟩ := locate hp hj hd
      have hh : 0 < hits (terms n k) (p^j) := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hdv⟩⟩
      split <;> omega
  · rw [ite_eq_right hd]
    omega

theorem lower_defect (n k : ℕ) :
    M n k * k.factorial ∣ M 0 k * (∏ x ∈ terms n k, x) := by
  let b := M n k + M 0 k + n + k + 1
  have nz : (∏ y ∈ terms n k, y) ≠ 0 := (prod_pos fun y hy => term_pos hy).ne'
  have hn := (Nat.factorial_pos k).ne'
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero (nonzero n k) hn)
    (mul_ne_zero (nonzero 0 k) nz)).mp
  intro p
  by_cases hp : p.Prime
  · have h1 : Nat.log p k < b := by have := Nat.log_le_self p k; unfold b; omega
    have h3 : ∀ y ∈ terms n k, 0 < y ∧ y ≤ b := by
      intro y hy
      exact ⟨term_pos hy,(bounds hy).2.trans (by unfold b;omega)⟩
    rw [Nat.factorization_mul (nonzero n k) hn,Nat.factorization_mul (nonzero 0 k) nz,
      Finsupp.add_apply,Finsupp.add_apply,product_layers hp h3,
      Nat.factorization_factorial hp h1,
      valuation_layers hp (nonzero n k) (show M n k ≤ b by unfold b;omega),
      valuation_layers hp (nonzero 0 k) (show M 0 k ≤ b by unfold b;omega),
      ← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun j hj => lcm_layer hp (mem_Ico.mp hj).1
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem upper_defect (m k : ℕ) :
    (∏ y ∈ terms m k, y) ∣ (k-1).factorial * M m k := by
  have hd : (∏ y ∈ terms m k, y) * Nat.factorial 0 ∣ (k-1).factorial * M m k :=
    product_divides (m:=m+k) (Nat.zero_le _) (Nat.pos_of_ne_zero (nonzero _ _))
      (fun _ hy => ⟨term_pos hy,(bounds hy).2⟩) (fun _ hy => term_dvd hy)
      (fun q hq => by simpa using (bounds_hits m k hq).2)
  simpa using hd

theorem defect_comparison {n m k : ℕ} (eq : M n k = M m k) :
    (m+1)^k ≤ M 0 k * (n+k)^k := by
  have hpos := Nat.factorial_pos k
  have h : (m+1)^k * k.factorial ≤ M 0 k * (n+k)^k * k.factorial := by
    have lo : (m+1)^k ≤ ∏ y ∈ terms m k, y := by
      calc
        _ = ∏ _ ∈ terms m k, (m+1) := by rw [prod_const];simp [terms]
        _ ≤ _ := Finset.prod_le_prod fun _ hy => (bounds hy).1
    have up : (∏ x ∈ terms n k, x) ≤ (n+k)^k := by
      calc
        _ ≤ ∏ _ ∈ terms n k, (n+k) := Finset.prod_le_prod fun _ hx => (bounds hx).2
        _ = _ := by rw [prod_const];simp [terms]
    have left := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos (k-1))
      (Nat.pos_of_ne_zero (nonzero m k))) (upper_defect m k)
    have right := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (nonzero 0 k))
      (prod_pos fun x hx => term_pos hx)) (lower_defect n k)
    rw [← eq] at left
    calc
      _ ≤ ((k-1).factorial * M n k) * k.factorial := Nat.mul_le_mul_right _ (lo.trans left)
      _ = (k-1).factorial * (M n k * k.factorial) := Nat.mul_assoc _ _ _
      _ ≤ k.factorial * (M 0 k * (n+k)^k) := Nat.mul_le_mul
        (Nat.factorial_le (by omega)) (right.trans (Nat.mul_le_mul_left _ up))
      _ = _ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right h hpos

end IntervalLCM
#print axioms IntervalLCM.lower_defect
#print axioms IntervalLCM.upper_defect
#print axioms IntervalLCM.defect_comparison
