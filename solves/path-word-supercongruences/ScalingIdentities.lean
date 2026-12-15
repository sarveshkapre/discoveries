import UnitShell
import UnitProducts

namespace BalaShiftedBinomial

open Finset
open scoped Nat

/-- Product of the factors `1 + x/j` for positive indices below `L`. -/
def quotientProduct (L : ℕ) (x : ℚ) : ℚ :=
  ∏ j ∈ range L, (1+x/(j : ℚ))

theorem scale_div {p : ℕ} (hp : 0 < p) (x : ℚ) (j : ℕ) :
    ((p : ℚ)*x)/((p*j : ℕ) : ℚ) = x/(j : ℚ) := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Nat.cast_mul,mul_div_mul_left _ _ hpq]

/-- Split the scaled product into the lower-scale product and its unit factors. -/
theorem product_scale {p : ℕ} (hp : 0 < p) (L : ℕ) (x : ℚ) :
    quotientProduct (p*L) ((p : ℚ)*x) =
      quotientProduct L x*unitProduct p (p*L) ((p : ℚ)*x) := by
  let f : ℕ → ℚ := fun j => 1+((p : ℚ)*x)/(j : ℚ)
  let u : ℕ → ℚ := fun j => 1+((p : ℚ)*x)*inverseWeight p 1 j
  let g : ℕ → ℚ := fun j => 1+x/(j : ℚ)
  have hdiv : ∏ j ∈ (range (p*L)).filter (fun j => p ∣ j), f j =
      ∏ j ∈ range L, g j := by
    apply prod_nbij' (· / p) (p * ·)
    · intro j hj
      obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
      have hlt : j < p*L := mem_range.mp hj₁
      have he := Nat.mul_div_cancel' hj₂
      exact mem_range.mpr (Nat.lt_of_mul_lt_mul_left (he.symm ▸ hlt))
    · intro j hj
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hp),
        dvd_mul_right _ _⟩
    · intro j hj
      exact Nat.mul_div_cancel' (mem_filter.mp hj).2
    · intro j _
      exact Nat.mul_div_cancel_left j hp
    · intro j hj
      dsimp [f,g]
      rw [← scale_div hp x (j/p), Nat.mul_div_cancel' (mem_filter.mp hj).2]
  have hu : ∏ j ∈ (range (p*L)).filter (fun j => ¬p ∣ j), f j = unitProduct p (p*L) ((p : ℚ)*x) := by
    change _ = ∏ j ∈ range (p*L), u j
    rw [← prod_filter_mul_prod_filter_not (range (p*L)) (fun j => p ∣ j) u]
    have h₁ : (∏ j ∈ (range (p*L)).filter (fun j => p ∣ j), u j) = 1 := by
      apply prod_eq_one
      intro j hj
      simp [u,inverseWeight,(mem_filter.mp hj).2]
    rw [h₁,one_mul]
    apply prod_congr rfl
    intro j hj
    simp [f,u,inverseWeight,(mem_filter.mp hj).2,div_eq_mul_inv]
  change (∏ j ∈ range (p*L), f j) = (∏ j ∈ range L,g j)*_
  rw [← prod_filter_mul_prod_filter_not (range (p*L)) (fun j => p ∣ j) f,hdiv,hu]

private theorem product_scale_inclusive {p : ℕ} (hp : 0 < p) (L : ℕ) (x : ℚ) :
    quotientProduct (p*L+1) ((p : ℚ)*x) =
      quotientProduct (L+1) x*unitProduct p (p*L) ((p : ℚ)*x) := by
  have hh := product_scale hp L x
  unfold quotientProduct at *
  rw [prod_range_succ, prod_range_succ, hh, scale_div hp]
  ring

private theorem adjacent_eq_product {N k : ℕ} (hk : 0 < k) :
    (adjacentBinomial N k : ℚ) = quotientProduct k (N : ℚ) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := Nat.ascFactorial_eq_factorial_mul_choose' (N+1) l
  rw [show N+1+l-1=N+l by omega] at h
  have hq : ((N+1).ascFactorial l : ℚ) = (l ! : ℚ)*((N+l).choose l : ℚ) := by
    exact_mod_cast h
  have hfact : (l ! : ℚ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  have hh : ((N+l).choose l : ℚ) = ((N+1).ascFactorial l : ℚ)/(l ! : ℚ) := by
    apply (eq_div_iff hfact).2
    linarith
  simp only [quotientProduct,adjacentBinomial,Nat.add_succ,Nat.succ_sub_one]
  rw [hh,Nat.ascFactorial_eq_prod_range,Nat.factorial_eq_prod_range_add_one,
    Nat.cast_prod,Nat.cast_prod,← prod_div_distrib,prod_range_succ']
  simp only [Nat.cast_zero,div_zero,add_zero,mul_one]
  apply prod_congr rfl
  intro j _
  have hden : ((j+1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [show N+1+j=N+(j+1) by omega,Nat.cast_add,add_div,div_self hden]
  ring

private theorem second_eq_product {N k : ℕ} (hk : 0 < k) :
    (secondBinomial N k : ℚ) = (-1)^N*quotientProduct (N+1) (-(2*(k : ℚ))) := by
  have he := descPochhammer_eval_eq_descFactorial ℚ (2*k-1) N
  rw [descPochhammer_eval_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul] at he
  have hfact : (N ! : ℚ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  unfold secondBinomial
  have hq : ((2*k-1).choose N : ℚ) =
      (∏ j ∈ range N, (((2*k-1 : ℕ) : ℚ) - (j : ℚ)))/(N ! : ℚ) := by
    apply (eq_div_iff hfact).2
    linarith
  have hneg : (-1 : ℚ)^N = ∏ _ ∈ range N, (-1 : ℚ) := by rw [prod_const,card_range]
  rw [hq,Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,← prod_div_distrib,
    hneg,quotientProduct,prod_range_succ']
  simp only [Nat.cast_zero,div_zero,add_zero,mul_one]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hj : ((j+1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega : 1 ≤ 2*k),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

/-- Exact splitting of the first binomial into its lower-scale value and its unit factors. -/
theorem first_scaling {p N k : ℕ} (hp : 0 < p) (hk : 0 < k) :
    (firstBinomial (p*N) (p*k) : ℚ) =
      (firstBinomial N k : ℚ)*unitProduct p (p*k) ((p*N : ℕ) : ℚ) := by
  have hpk := Nat.mul_pos hp hk
  rw [first_eq_quotient hpk,first_eq_quotient hk,adjacent_eq_product hpk,
    adjacent_eq_product hk,Nat.cast_mul,scale_div hp,product_scale hp]
  ring

/-- Exact splitting of the second binomial, including the cases where it vanishes. -/
theorem second_scaling {p N k : ℕ} (hp : 0 < p) (hpp : Odd p) (hk : 0 < k) :
    (secondBinomial (p*N) (p*k) : ℚ) =
      (secondBinomial N k : ℚ)*unitProduct p (p*N) (-(2*((p*k : ℕ) : ℚ))) := by
  have hpneg : (-1 : ℚ)^p = -1 := hpp.neg_one_pow
  rw [second_eq_product (Nat.mul_pos hp hk),second_eq_product hk,pow_mul,hpneg,
    show -(2*((p*k : ℕ) : ℚ)) = (p : ℚ)*(-(2*(k : ℚ))) by push_cast; ring,
    product_scale_inclusive hp]
  ring

#print axioms first_scaling
#print axioms second_scaling

end BalaShiftedBinomial
