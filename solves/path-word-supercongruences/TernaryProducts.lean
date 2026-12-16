import TernaryBlocks

namespace DeBruijnTernary

open Finset
open scoped Nat

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- A lower bound on the valuation, allowing zero as well. -/
def valGE (k : ℤ) (x : ℚ) : Prop := x = 0 ∨ k ≤ padicValRat 3 x

theorem valGE_zero (k : ℤ) : valGE k 0 := Or.inl rfl

theorem valGE_mono {x : ℚ} {k l : ℤ} (hkl : k ≤ l) (hx : valGE l x) : valGE k x :=
  hx.imp_right (hkl.trans ·)

theorem valGE_add {x y : ℚ} {k : ℤ} (hx : valGE k x) (hy : valGE k y) :
    valGE k (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

theorem valGE_neg {x : ℚ} {k : ℤ} (hx : valGE k x) : valGE k (-x) := by
  rcases hx with rfl | hx
  · simp [valGE]
  · exact Or.inr (by rwa [padicValRat.neg])

theorem valGE_sub {x y : ℚ} {k : ℤ} (hx : valGE k x) (hy : valGE k y) :
    valGE k (x-y) := by
  simpa only [sub_eq_add_neg] using valGE_add hx (valGE_neg hy)

theorem valGE_mul {x y : ℚ} {k l : ℤ} (hx : valGE k x) (hy : valGE l y) :
    valGE (k+l) (x*y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [valGE]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [valGE]
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0))

theorem valGE_sum {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, valGE k (f i)) :
    valGE k (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    rw [sum_cons]
    exact valGE_add (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

theorem valGE_prod (s : Finset ι) (f : ι → ℚ) (k : ι → ℤ)
    (hf : ∀ i ∈ s, valGE (k i) (f i)) :
    valGE (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    rw [prod_cons, sum_cons]
    exact valGE_mul (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

theorem valGE_prod_sub_one {k : ℤ} (hk : 0 ≤ k) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, valGE k (f i - 1)) :
    valGE k ((∏ i ∈ s, f i) - 1) := by
  induction s using Finset.cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    rw [prod_cons]
    have h₁ := hf i (mem_cons_self _ _)
    have h₂ := ih (fun j hj => hf j (mem_cons_of_mem hj))
    have hf0 : valGE 0 (f i) := by
      have he : f i = (f i - 1) + 1 := by ring
      rw [he]
      exact valGE_add (valGE_mono hk h₁) (by simp [valGE])
    have he : f i * ∏ j ∈ s, f j - 1 = f i * ((∏ j ∈ s, f j) - 1) + (f i - 1) := by ring
    rw [he]
    exact valGE_add (by simpa only [zero_add] using valGE_mul hf0 h₂) h₁

theorem central_valuation_mul_three (n : ℕ) :
    padicValNat 3 (central (3*n)) = padicValNat 3 (central n) := by
  have hval (j : ℕ) : padicValNat 3 (central j) + 2 * padicValNat 3 (j !) = j := by
    have h := sub_one_mul_padicValNat_factorial (p := 3) j
    have hd := Nat.digit_sum_le 3 j
    rw [central_valuation]
    omega
  have h := hval (3*n)
  rw [padicValNat_factorial_mul n] at h
  have h' := hval n
  omega

theorem relative_central_scaling_down {j t : ℕ} (ht : 0 < t)
    (hj : j ≠ 0) (hv : t ≤ padicValNat 3 j) :
    valGE (3*(t : ℤ)-1) ((central (j/3) : ℚ) / (central j : ℚ) - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hd := (padicValNat_dvd_iff_le hj).2 hv
  obtain ⟨n, he⟩ := (dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero t)) hd)
  have hquot : j/3 = n := by rw [he, Nat.mul_div_cancel_left _ (by decide)]
  have hdn : 3^t ∣ n := by
    rw [he, pow_succ'] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide) hd
  let x : ℚ := (central (3*n) : ℚ) / (central n : ℚ)
  have hnum : (central (3*n) : ℚ) ≠ 0 := by exact_mod_cast (central_pos (3*n)).ne'
  have hden : (central n : ℚ) ≠ 0 := by exact_mod_cast (central_pos n).ne'
  have hx : x ≠ 0 := div_ne_zero hnum hden
  have hxval : padicValRat 3 x = 0 := by
    unfold x
    rw [padicValRat.div hnum hden, padicValRat.of_nat, padicValRat.of_nat,
      central_valuation_mul_three, sub_self]
  have hr : (central n : ℚ) / (central (3*n) : ℚ) - 1 = -(x - 1) * x⁻¹ := by
    dsimp [x]
    field_simp
    ring
  have hstep : valGE (3*(t : ℤ)+2) (x - 1) :=
    relative_central_scaling t n hdn
  rw [hquot, he, hr]
  have hxunit : valGE 0 x⁻¹ := Or.inr (by rw [padicValRat.inv, hxval, neg_zero])
  simpa only [Nat.cast_succ, mul_add, Int.reduceMul, add_sub_assoc, Int.reduceSub, add_zero] using
    valGE_mul (valGE_neg hstep) hxunit


/-- The original logarithmic coefficient at a positive index. -/
def alpha (c r j : ℕ) : ℚ := ((c * 3^r : ℕ) : ℚ) * (central j : ℚ) / (j : ℚ)

/-- The coefficient after dilation of the argument by three. -/
def beta (c r j : ℕ) : ℚ :=
  if 3 ∣ j then ((c * 3^r : ℕ) : ℚ) * (central (j/3) : ℚ) / (j : ℚ) else 0

theorem alpha_valuation {c r j : ℕ} (hc : c ≠ 0) (hj : j ≠ 0) :
    padicValRat 3 (alpha c r j) =
      (padicValNat 3 c : ℤ) + (r : ℤ) - (padicValNat 3 j : ℤ) +
        (padicValNat 3 (central j) : ℤ) := by
  have hcp : c * 3^r ≠ 0 := mul_ne_zero hc (pow_ne_zero _ (by decide))
  have hcj := (central_pos j).ne'
  unfold alpha
  rw [padicValRat.div (by positivity) (by exact_mod_cast hj),
    padicValRat.mul (by exact_mod_cast hcp) (by exact_mod_cast hcj)]
  simp only [padicValRat.of_nat, padicValNat.mul hc (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0)), padicValNat.pow,
    padicValNat_self, Nat.mul_one, Nat.cast_add]
  ring

theorem beta_eq_alpha_mul_ratio {c r j : ℕ} (hj : 3 ∣ j) :
    beta c r j = alpha c r j * ((central (j/3) : ℚ) / (central j : ℚ)) := by
  unfold beta alpha
  rw [if_pos hj]
  have hcentral : (central j : ℚ) ≠ 0 := by exact_mod_cast (central_pos j).ne'
  by_cases hz : j = 0
  · simp [hz]
  have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hz
  field_simp

/-- The terms in the exponential with all part valuations below the
dilation level agree termwise at any degree divisible by that level. -/
theorem low_product_congruence (s : Finset ι) (a : ι → ℕ) {c r : ℕ}
    (hc : c ≠ 0) (hpos : ∀ i ∈ s, 0 < a i) (hsum : 0 < ∑ i ∈ s, a i)
    (hdiv : 3^r ∣ ∑ i ∈ s, a i) (hlow : ∀ i ∈ s, padicValNat 3 (a i) < r) :
    valGE ((padicValNat 3 c : ℤ) + 3*r)
      (((∏ i ∈ s, alpha c r (a i)) - (∏ i ∈ s, beta c r (a i))) / (s.card.factorial : ℚ)) := by
  classical
  let v : ι → ℕ := fun i => padicValNat 3 (a i)
  have hs : s.Nonempty := by
    by_contra! h
    simp [h] at hsum
  obtain ⟨i, hi, hmin⟩ := exists_min_image s v hs
  let t := v i
  let h := padicValNat 3 c
  have ht : t < r := hlow i hi
  have hne : ∀ j ∈ s, a j ≠ 0 := fun j hj => (hpos j hj).ne'
  obtain ⟨j, hj, hji, _⟩ := exists_second_minimum s a hi hne hmin
    ((pow_dvd_pow 3 (by omega : t+1 ≤ r)).trans hdiv)
  have hs2 : 2 ≤ s.card := one_lt_card.mpr ⟨j, hj, i, hi, hji⟩
  have hdef := deficit_sum_bound s a hi hne r hlow hmin hdiv
  change 2 * (r - t) + s.card - 2 ≤ ∑ j ∈ s, (r - v j) at hdef
  have hdigit := central_valuation_sum_bound s a hdiv hsum ⟨i, hi, hne i hi, rfl⟩
  let A : ℚ := ∏ j ∈ s, alpha c r (a j)
  let B : ℚ := ∏ j ∈ s, beta c r (a j)
  let M := s.card
  let f : ι → ℤ := fun j => (h : ℤ) + ((r - v j : ℕ) : ℤ) + (padicValNat 3 (central (a j)) : ℤ)
  have hA := valGE_prod s (fun j => alpha c r (a j)) f (by
    intro j hj
    right
    rw [alpha_valuation hc (hne j hj)]
    dsimp [f, h, v]
    rw [Nat.cast_sub (Nat.le_of_lt (hlow j hj))]
    omega)
  have hf : (∑ j ∈ s, f j) =
      (M : ℤ)*h + (↑(∑ j ∈ s, (r-v j)) : ℤ) + (↑(∑ j ∈ s, padicValNat 3 (central (a j))) : ℤ) := by
    simp only [f, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_sum, M]
  rw [hf] at hA
  have haBound : valGE (4 * ((r : ℤ) - t) + 1 + M - 2 + M*h) A := by
    have ht' : t ≤ r := Nat.le_of_lt ht
    have h2 : 2 ≤ 2 * (r - t) + s.card := by omega
    have hhdigit : 1 + 2 * (r-t) ≤ ∑ j ∈ s, padicValNat 3 (central (a j)) := hdigit
    apply valGE_mono _ hA
    have hhdef := Int.ofNat_le.mpr hdef
    have hhDigit := Int.ofNat_le.mpr hhdigit
    simp only [Nat.cast_sub h2, Nat.cast_sub ht', Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat] at hhdef hhDigit
    have hlhs : (4 * ((r : ℤ) - t) + 1 + M - 2 + M*h) =
        (M : ℤ)*h + (2*((r : ℤ)-t) + M - 2) + (1 + 2*((r : ℤ)-t)) := by ring
    rw [hlhs]
    exact add_le_add (add_le_add (le_refl _) hhdef) hhDigit
  have hfact : valGE (-(M : ℤ)+2) ((M ! : ℚ)⁻¹) := by
    right
    have hval : padicValRat 3 ((M ! : ℕ) : ℚ) = (padicValNat 3 (M !) : ℤ) :=
      padicValRat.of_nat
    rw [padicValRat.inv, hval]
    have hbound : padicValNat 3 (M !) ≤ M - 2 := factorial_valuation_le_sub_two hs2
    have hf := Int.ofNat_le.mpr hbound
    rw [Nat.cast_sub (show 2 ≤ M from hs2)] at hf
    omega
  by_cases ht0 : t = 0
  · have hb : B = 0 := by
      dsimp [B]
      apply prod_eq_zero hi
      have hi3 : ¬3 ∣ a i := by
        intro hd
        have hv := one_le_padicValNat_of_dvd (hne i hi) hd
        change 1 ≤ t at hv
        omega
      simp [beta, hi3]
    change valGE _ ((A-B) / (M ! : ℚ))
    rw [hb, sub_zero, div_eq_mul_inv]
    apply valGE_mono _ (valGE_mul haBound hfact)
    have hh : (h : ℤ) ≤ (M : ℤ)*h := by
      have hMl : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ s.card by omega)
      simpa using mul_le_mul_of_nonneg_right hMl (Int.natCast_nonneg h)
    change (h : ℤ) + 3*r ≤ _
    simp only [ht0, Nat.cast_zero, sub_zero]
    omega
  · let w : ι → ℚ := fun j => (central (a j/3) : ℚ) / (central (a j) : ℚ)
    have hw : ∀ j ∈ s, valGE (3 * (t : ℤ) - 1) (w j - 1) := fun j hj =>
      relative_central_scaling_down (Nat.pos_of_ne_zero ht0) (hne j hj) (hmin j hj)
    have hw' := valGE_prod_sub_one (by omega : 0 ≤ 3 * (t : ℤ)-1) s w hw
    have hb : B = A * ∏ j ∈ s, w j := by
      dsimp [A, B]
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro j hj
      apply beta_eq_alpha_mul_ratio
      have hv : t ≤ padicValNat 3 (a j) := hmin j hj
      have hd : 3^1 ∣ a j := (padicValNat_dvd_iff_le (hne j hj)).2 (by omega)
      simpa using hd
    change valGE _ ((A-B) / (M ! : ℚ))
    rw [hb, div_eq_mul_inv]
    have he : A - A * ∏ j ∈ s, w j = A * (-((∏ j ∈ s, w j) - 1)) := by ring
    rw [he]
    apply valGE_mono _ (valGE_mul (valGE_mul haBound (valGE_neg hw')) hfact)
    have hh : (h : ℤ) ≤ (M : ℤ)*h := by
      have hMl : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ s.card by omega)
      simpa using mul_le_mul_of_nonneg_right hMl (Int.natCast_nonneg h)
    change (h : ℤ) + 3*r ≤ _
    omega


theorem cast_nat_valGE (n : ℕ) : valGE (padicValNat 3 n) (n : ℚ) := by
  exact Or.inr (le_of_eq padicValRat.of_nat.symm)

theorem central_step_absolute {n : ℕ} (hn : n ≠ 0) :
    valGE (3 * ((padicValNat 3 n : ℤ) + 1))
      ((central (3*n) : ℚ) - (central n : ℚ)) := by
  have hr := relative_central_scaling (padicValNat 3 n) n pow_padicValNat_dvd
  have hB : valGE 1 (central n : ℚ) := by
    apply valGE_mono _ (cast_nat_valGE (central n))
    exact_mod_cast central_valuation_pos (Nat.pos_of_ne_zero hn)
  have he : (central (3*n) : ℚ) - (central n : ℚ) =
      ((central (3*n) : ℚ) / (central n : ℚ) - 1) * (central n : ℚ) := by
    have hne : (central n : ℚ) ≠ 0 := by exact_mod_cast (central_pos n).ne'
    field_simp
  rw [he]
  exact valGE_mono (by omega) (valGE_mul hr hB)

theorem central_iterate_absolute {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    valGE (3 * ((padicValNat 3 n : ℤ) + 1))
      ((central (3^k*n) : ℚ) - (central n : ℚ)) := by
  induction k with
  | zero => simp [valGE]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have hk : 3^k*n ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hn
    have hval : padicValNat 3 (3^k*n) = k + padicValNat 3 n := by
      rw [padicValNat.mul (pow_ne_zero _ (by decide)) hn, padicValNat.pow,
        padicValNat_self, mul_one]
    have hstep := central_step_absolute hk
    rw [hval] at hstep
    have h := valGE_add (valGE_mono (by omega) hstep) ih
    convert h using 1
    ring

end DeBruijnTernary
