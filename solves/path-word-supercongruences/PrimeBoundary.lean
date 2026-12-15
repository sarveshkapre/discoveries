import Mathlib

namespace BalaShiftedBinomial

open Finset

def summand (A B N k : ℕ) : ℤ :=
  Ring.choose ((N : ℤ)+k-1) k ^ A * Ring.choose (2*(k : ℤ)-1) N ^ B

def sequence (A B N : ℕ) : ℤ :=
  ∑ k ∈ range (N+1), summand A B N k

private theorem power_product_dvd {p A B : ℕ} {x y : ℤ}
    (hA : 2 ≤ A) (hB : 1 ≤ B) (hx : (p : ℤ) ∣ x) (hy : (p : ℤ) ∣ y) :
    (p : ℤ)^3 ∣ x^A*y^B := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hB
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨u^2*v*((p : ℤ)*u)^a*((p : ℤ)*v)^b, ?_⟩
  rw [pow_add, pow_add]
  ring

private theorem prime_boundary_term {p A B k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA : 2 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k) (hk' : k ≤ p-1) :
    (p : ℤ)^3 ∣ summand A B (p-1) k := by
  have h₁ : ((p-1 : ℕ) : ℤ)+(k : ℤ)-1 = ((p+k-2 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p+k)]
    ring
  have h₂ : 2*(k : ℤ)-1 = ((2*k-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  unfold summand
  rw [h₁,h₂,Ring.choose_natCast,Ring.choose_natCast]
  by_cases htop : 2*k-1 < p-1
  · rw [Nat.choose_eq_zero_of_lt htop,Nat.cast_zero,zero_pow (by omega : B ≠ 0),mul_zero]
    exact dvd_zero _
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hd₁ : p ∣ (p+k-2).choose k := hp.dvd_choose (by omega) (by omega) (by omega)
  have hd₂ : p ∣ (2*k-1).choose (p-1) := hp.dvd_choose (by omega) (by omega) (by omega)
  exact power_product_dvd hA hB (by exact_mod_cast hd₁) (by exact_mod_cast hd₂)

/-- The (p-1) congruence, with the source's generalized binomial at zero. -/
theorem prime_boundary {p A B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA : 2 ≤ A) (hB : 1 ≤ B) :
    sequence A B (p-1) ≡ sequence A B 0 [ZMOD (p : ℤ)^3] := by
  have he : Even (p-1) := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m,by omega⟩
  have h0 : summand A B (p-1) 0 = 1 := by
    have heZ : Even ((p-1 : ℕ) : ℤ) := by exact_mod_cast he
    simp [summand, Ring.choose_neg', Ring.multichoose_one, Int.negOnePow_even _ heZ]
  have hz : sequence A B 0 = 1 := by simp [sequence, summand]
  have hsum : (p : ℤ)^3 ∣ ∑ k ∈ range (p-1), summand A B (p-1) (k+1) := by
    apply dvd_sum
    intro k hk
    exact prime_boundary_term hp hp5 hA hB (by omega)
      (Nat.succ_le_of_lt (mem_range.mp hk))
  unfold sequence
  rw [sum_range_succ', h0]
  change (∑ k ∈ range (p-1), summand A B (p-1) (k+1))+1 ≡
    sequence A B 0 [ZMOD (p : ℤ)^3]
  rw [hz, Int.modEq_iff_dvd, show 1-((∑ k ∈ range (p-1), summand A B (p-1) (k+1))+1) =
      -(∑ k ∈ range (p-1), summand A B (p-1) (k+1)) by ring]
  exact dvd_neg.mpr hsum

#print axioms prime_boundary

end BalaShiftedBinomial
