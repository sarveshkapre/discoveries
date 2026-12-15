import PrimeLocal
import Mathlib.Algebra.BigOperators.Module

namespace BalaShiftedBinomial

open Finset DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

def inverseWeight (p m j : ℕ) : ℚ :=
  if p ∣ j then 0 else ((j : ℚ)⁻¹)^m

def harmonic (p m L : ℕ) : ℚ :=
  ∑ j ∈ range L, inverseWeight p m j

omit [Fact p.Prime] in
theorem valuation_nat (j : ℕ) : valGE p (padicValNat p j : ℤ) (j : ℚ) :=
  Or.inr (by rw [padicValRat.of_nat])

omit [Fact p.Prime] in
theorem nat_integral (j : ℕ) : valGE p 0 (j : ℚ) :=
  valGE_mono (Int.natCast_nonneg _) (valuation_nat j)

theorem power_valuation {x : ℚ} {v : ℤ} (hx : valGE p v x) (m : ℕ) :
    valGE p ((m : ℤ)*v) (x^m) := by
  induction m with
  | zero => simp [valGE]
  | succ m ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact valGE_mul ih hx

private theorem inverse_integral {j : ℕ} (hj : ¬ p ∣ j) : valGE p 0 (j : ℚ)⁻¹ := by
  right
  rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hj]
  norm_num

theorem inverseWeight_integral (m j : ℕ) : valGE p 0 (inverseWeight p m j) := by
  unfold inverseWeight
  split_ifs with hj
  · exact valGE_zero _ _
  · simpa only [mul_zero] using power_valuation (inverse_integral hj) m

theorem harmonic_integral (m L : ℕ) : valGE p 0 (harmonic p m L) :=
  valGE_sum _ _ (fun j _ => inverseWeight_integral m j)

private theorem padic_power_valuation (s : ℕ) : valGE p (s : ℤ) ((p : ℚ)^s) := by
  have hp : p.Prime := Fact.out
  right
  rw [padicValRat.pow, padicValRat.self hp.one_lt, mul_one]

private theorem equal_residues_valGE {a b s : ℕ} (h : a ≡ b [MOD p^s]) :
    valGE p (s : ℤ) ((a : ℚ)-(b : ℚ)) := by
  change a % p^s = b % p^s at h
  have ha : (a : ℚ) = (a % p^s : ℕ) + (p : ℚ)^s * (a / p^s : ℕ) := by
    exact_mod_cast (Nat.mod_add_div a (p^s)).symm
  have hb : (b : ℚ) = (b % p^s : ℕ) + (p : ℚ)^s * (b / p^s : ℕ) := by
    exact_mod_cast (Nat.mod_add_div b (p^s)).symm
  rw [ha, hb, h]
  have he : (↑(b % p^s) : ℚ) + (p : ℚ)^s * ↑(a / p^s) -
      (↑(b % p^s) + (p : ℚ)^s * ↑(b / p^s)) =
        (p : ℚ)^s * ((a / p^s : ℕ) - (b / p^s : ℕ)) := by ring
  rw [he]
  simpa only [add_zero] using valGE_mul (padic_power_valuation (p := p) s)
    (valGE_sub (nat_integral (p := p) (a / p^s)) (nat_integral (p := p) (b / p^s)))

theorem powers_congruent {x y : ℚ} {s : ℤ}
    (hx : valGE p 0 x) (hy : valGE p 0 y) (h : valGE p s (x-y)) (m : ℕ) :
    valGE p s (x^m-y^m) := by
  induction m with
  | zero => simp [valGE]
  | succ m ih =>
    have hxm : valGE p 0 (x^m) := by simpa only [mul_zero] using power_valuation hx m
    rw [pow_succ, pow_succ, show x^m*x-y^m*y = x^m*(x-y)+(x^m-y^m)*y by ring]
    exact valGE_add (by simpa only [zero_add] using valGE_mul hxm h)
      (by simpa only [add_zero] using valGE_mul ih hy)

theorem inverseWeight_periodic (m : ℕ) {a b s : ℕ} (hs : 0 < s)
    (h : a ≡ b [MOD p^s]) : valGE p (s : ℤ) (inverseWeight p m a-inverseWeight p m b) := by
  have hd : p ∣ a ↔ p ∣ b := h.dvd_iff (dvd_pow_self p hs.ne')
  by_cases ha : p ∣ a
  · simp [inverseWeight, ha, hd.mp ha, valGE]
  have hb : ¬ p ∣ b := fun hb => ha (hd.mpr hb)
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast (fun he => ha (he ▸ dvd_zero p) : a ≠ 0)
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (fun he => hb (he ▸ dvd_zero p) : b ≠ 0)
  simp only [inverseWeight, if_neg ha, if_neg hb]
  apply powers_congruent (inverse_integral ha) (inverse_integral hb) _ m
  have he : (a : ℚ)⁻¹ - (b : ℚ)⁻¹ = ((b : ℚ)-(a : ℚ))*(a : ℚ)⁻¹*(b : ℚ)⁻¹ := by
    field_simp
  rw [he]
  simpa only [add_zero] using valGE_mul
    (valGE_mul (equal_residues_valGE h.symm) (inverse_integral ha)) (inverse_integral hb)

omit [Fact p.Prime] in
@[simp] theorem inverseWeight_zero (m : ℕ) : inverseWeight p m 0 = 0 := by
  simp [inverseWeight]

private theorem shifted_block (m s a L : ℕ) (hs : 0 < s) :
    valGE p (s : ℤ)
      ((∑ j ∈ range L, inverseWeight p m (p^s*a+j)) - harmonic p m L) := by
  unfold harmonic
  rw [← sum_sub_distrib]
  apply valGE_sum
  intro j _
  apply inverseWeight_periodic m hs
  exact Nat.mul_add_mod _ _ _

theorem harmonic_complete_blocks (m s a : ℕ) (hs : 0 < s) :
    valGE p (s : ℤ) (harmonic p m (p^s*a) - (a : ℚ)*harmonic p m (p^s)) := by
  induction a with
  | zero => simp [harmonic, valGE]
  | succ a ih =>
    rw [Nat.mul_succ]
    have hsplit : harmonic p m (p^s*a+p^s) =
        harmonic p m (p^s*a) + ∑ j ∈ range (p^s), inverseWeight p m (p^s*a+j) :=
      sum_range_add _ _ _
    rw [hsplit, Nat.cast_succ, add_mul, one_mul]
    convert valGE_add ih (shifted_block m s a (p^s) hs) using 1
    ring

/-- Complete unit blocks give a general bound for higher reciprocal moments. -/
theorem harmonic_moment_bound (m s a : ℕ) (hs : 0 < s) :
    valGE p ((s : ℤ)-1) (harmonic p m (p^s*a)) := by
  suffices h : valGE p ((s : ℤ)-1) (harmonic p m (p^s)) by
    have h1 := valGE_mono (by omega : (s : ℤ)-1 ≤ (s : ℤ))
      (harmonic_complete_blocks (p := p) m s a hs)
    have h2 : valGE p ((s : ℤ)-1) ((a : ℚ)*harmonic p m (p^s)) := by
      simpa only [zero_add] using valGE_mul (nat_integral (p := p) a) h
    have hsum := valGE_add h1 h2
    rwa [sub_add_cancel] at hsum
  clear a
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hzero : s = 0
    · subst s
      simpa using harmonic_integral (p := p) m p
    have hs' : 0 < s := Nat.pos_of_ne_zero hzero
    have h := harmonic_complete_blocks (p := p) m s p hs'
    have hx := valGE_mul (padic_power_valuation (p := p) 1) (ih hs')
    norm_num only [Nat.cast_one, pow_one] at hx
    have ht : valGE p (s : ℤ) ((p : ℚ)*harmonic p m (p^s)) :=
      valGE_mono (by omega) hx
    have hsum := valGE_add h ht
    simpa only [sub_add_cancel, ← pow_succ, Nat.cast_succ, add_sub_cancel_right] using hsum

private theorem weight_twice (j : ℕ) (hp5 : 5 ≤ p) :
    inverseWeight p 2 (2*j) = (1/4 : ℚ)*inverseWeight p 2 j := by
  have hp : p.Prime := Fact.out
  have htwo : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hiff : p ∣ 2*j ↔ p ∣ j := by rw [hp.dvd_mul]; simp [htwo]
  by_cases h : p ∣ j
  · simp [inverseWeight, h, hiff.mpr h]
  simp only [inverseWeight, if_neg h, if_neg (h ∘ hiff.mp), Nat.cast_mul,
    Nat.cast_ofNat, mul_inv_rev, mul_pow]
  ring

private theorem harmonic_square_block (s : ℕ) (hs : 0 < s) (hp5 : 5 ≤ p) :
    valGE p (s : ℤ) (harmonic p 2 (p^s)) := by
  have hp : p.Prime := Fact.out
  let q := p^s
  have hq0 : 0 < q := pow_pos hp.pos _
  have hqOdd : Odd q := (hp.odd_of_ne_two (by omega)).pow
  have htwo : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hC : q.Coprime 2 := (hp.coprime_iff_not_dvd.mpr htwo).pow_left s
  have hmap : (∑ j ∈ range q, inverseWeight p 2 ((2*j)%q)) = harmonic p 2 q := by
    unfold harmonic
    refine sum_bij (fun j _ => (2*j)%q) (fun j _ => mem_range.mpr (Nat.mod_lt _ hq0)) ?_ ?_
      (fun _ _ => rfl)
    · intro a ha b hb he
      have h : 2*a ≡ 2*b [MOD q] := he
      have h' := Nat.ModEq.cancel_left_of_coprime hC h
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt (mem_range.mp hb)] using h'
    · intro b hb
      have hb' := mem_range.mp hb
      obtain ⟨c, hc⟩ := hqOdd
      by_cases he : b%2=0
      · refine ⟨b/2,mem_range.mpr (by omega),?_⟩
        rw [show 2*(b/2)=b by omega, Nat.mod_eq_of_lt hb']
      · refine ⟨(b+q)/2,mem_range.mpr (by omega),?_⟩
        rw [show 2*((b+q)/2)=b+q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb']
  have h := valGE_sum (range q)
    (fun j => inverseWeight p 2 ((2*j)%q)-inverseWeight p 2 (2*j))
    (fun j _ => inverseWeight_periodic 2 hs (Nat.mod_modEq (2*j) q))
  rw [sum_sub_distrib, hmap] at h
  simp_rw [weight_twice _ hp5] at h
  rw [← mul_sum] at h
  change valGE p (s : ℤ) (harmonic p 2 q - (1/4 : ℚ)*harmonic p 2 q) at h
  have h3 : ¬ p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega
  have hscale : valGE p 0 (4/3 : ℚ) := by
    simpa only [zero_add, div_eq_mul_inv, Nat.cast_ofNat] using
      valGE_mul (nat_integral (p := p) 4) (inverse_integral h3)
  have hh := valGE_mul h hscale
  rw [add_zero, show (harmonic p 2 q-(1/4 : ℚ)*harmonic p 2 q)*(4/3 : ℚ) =
      harmonic p 2 q by ring] at hh
  exact hh

private theorem weight_square_reflect {j L s : ℕ} (hs : 0 < s) (hj : j ≤ L)
    (hL : p^s ∣ L) :
    valGE p (s : ℤ) (inverseWeight p 2 j-inverseWeight p 2 (L-j)) := by
  have hpL : p ∣ L := dvd_trans (dvd_pow_self p hs.ne') hL
  have hiff : p ∣ j ↔ p ∣ L-j := by
    constructor
    · exact Nat.dvd_sub hpL
    · intro h
      have he := Nat.dvd_sub hpL h
      rwa [show L-(L-j)=j by omega] at he
  by_cases h : p ∣ j
  · simp [inverseWeight,h,hiff.mp h,valGE]
  have hj' : ¬p ∣ L-j := fun he => h (hiff.mpr he)
  have hqj : (j : ℚ) ≠ 0 := by exact_mod_cast (fun e => h (e ▸ dvd_zero p) : j ≠ 0)
  have hqj' : ((L-j : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (fun e => hj' (e ▸ dvd_zero p) : L-j ≠ 0)
  have he : (j : ℚ)⁻¹+((L-j : ℕ) : ℚ)⁻¹ =
      (L : ℚ)* (j : ℚ)⁻¹*((L-j : ℕ) : ℚ)⁻¹ := by
    have he' : (j : ℚ)+((L-j : ℕ) : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hj
    field_simp
    linarith
  have hL' : valGE p (s : ℤ) (L : ℚ) := by
    obtain ⟨a,rfl⟩ := hL
    rw [Nat.cast_mul,Nat.cast_pow]
    simpa only [add_zero] using valGE_mul (padic_power_valuation (p := p) s) (nat_integral a)
  have hsum : valGE p (s : ℤ) ((j : ℚ)⁻¹+((L-j : ℕ) : ℚ)⁻¹) := by
    rw [he]
    simpa only [add_zero] using valGE_mul (valGE_mul hL' (inverse_integral h)) (inverse_integral hj')
  have hdiff := valGE_sub (inverse_integral h) (inverse_integral hj')
  simpa only [add_zero,inverseWeight,if_neg h,if_neg hj',← sq_sub_sq] using valGE_mul hsum hdiff

private theorem harmonic_square_half (s : ℕ) (hs : 0 < s) (hp5 : 5 ≤ p) :
    valGE p (s : ℤ) (harmonic p 2 (p^s/2+1)) := by
  have hp : p.Prime := Fact.out
  let q := p^s
  let h := q/2
  have hqOdd : Odd q := (hp.odd_of_ne_two (by omega)).pow
  have he : q = h+1+h := by
    obtain ⟨c, hc⟩ := hqOdd
    dsimp [h]
    omega
  have htotal : harmonic p 2 q = harmonic p 2 (h+1) +
      ∑ j ∈ range h, inverseWeight p 2 (h+1+j) := by
    rw [he]
    exact sum_range_add _ _ _
  have hreflect : (∑ j ∈ range h, inverseWeight p 2 (h-j)) =
      harmonic p 2 (h+1) := by
    unfold harmonic
    rw [sum_range_succ', inverseWeight_zero, add_zero]
    calc
      _ = ∑ j ∈ range h, inverseWeight p 2 ((h-1-j)+1) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        congr 1
        omega
      _ = _ := sum_range_reflect (fun j => inverseWeight p 2 (j+1)) h
  have hpair := valGE_sum (range h)
    (fun j => inverseWeight p 2 (h+1+j)-inverseWeight p 2 (h-j)) (fun j hj => by
      have hj' := mem_range.mp hj
      have hb := weight_square_reflect (p := p) (j := h+1+j) (L := q) hs
        (by omega) (dvd_refl (p^s))
      rwa [show q-(h+1+j)=h-j by omega] at hb)
  rw [sum_sub_distrib,hreflect] at hpair
  have hfull := harmonic_square_block (p := p) s hs hp5
  change valGE p (s : ℤ) (harmonic p 2 q) at hfull
  rw [htotal] at hfull
  have h2 := valGE_sub hfull hpair
  rw [show harmonic p 2 (h+1)+∑ j ∈ range h, inverseWeight p 2 (h+1+j) -
      ((∑ j ∈ range h, inverseWeight p 2 (h+1+j))-harmonic p 2 (h+1)) =
      harmonic p 2 (h+1)*2 by ring] at h2
  have hne : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  simpa only [add_zero,Nat.cast_ofNat,mul_inv_cancel_right₀ (by norm_num : (2 : ℚ) ≠ 0)] using
    valGE_mul h2 (inverse_integral hne)

/-- The inverse-square prefix cancels at a block endpoint and at its midpoint. -/
theorem harmonic_square_prefix (s k : ℕ) (hp5 : 5 ≤ p)
    (hd : p^s ∣ k ∨ p^s ∣ (2*k+1)) :
    valGE p (s : ℤ) (harmonic p 2 (k+1)) := by
  by_cases hs0 : s = 0
  · subst s
    exact harmonic_integral 2 (k+1)
  have hs : 0 < s := Nat.pos_of_ne_zero hs0
  have hp : p.Prime := Fact.out
  let q := p^s
  have hq0 : 0 < q := pow_pos hp.pos _
  have hb (a : ℕ) : valGE p (s : ℤ) (harmonic p 2 (q*a)) := by
    have h := harmonic_complete_blocks (p := p) 2 s a hs
    have ha : valGE p (s : ℤ) ((a : ℚ)*harmonic p 2 q) := by
      simpa only [zero_add] using valGE_mul (nat_integral (p := p) a)
        (harmonic_square_block s hs hp5)
    have hh := valGE_add h ha
    rwa [sub_add_cancel] at hh
  change q ∣ k ∨ q ∣ (2*k+1) at hd
  rcases hd with h | h
  · obtain ⟨a,rfl⟩ := h
    have hdiv : p ∣ q*a := dvd_mul_of_dvd_left (dvd_pow_self p hs.ne') a
    unfold harmonic at *
    rw [sum_range_succ, inverseWeight, if_pos hdiv, add_zero]
    exact hb a
  · have hk : k = q*(k/q) + k%q := (Nat.div_add_mod k q).symm
    have hres : q ∣ (2*(k%q)+1) := by
      have he : 2*k+1 = q*(2*(k/q)) + (2*(k%q)+1) := by
        calc
          _ = 2*(q*(k/q)+k%q)+1 := congrArg (fun j => 2*j+1) hk
          _ = _ := by ring
      rw [he] at h
      exact (Nat.dvd_add_iff_right (dvd_mul_right q _)).2 h
    have he : 2*(k%q)+1 = q := by
      obtain ⟨b, hb⟩ := hres
      have hlt := Nat.mod_lt k hq0
      have h1 : 0 < b := by
        by_contra! hn
        simp [Nat.eq_zero_of_le_zero hn] at hb
      have h2 : b < 2 := by
        by_contra! hn
        have hmul := Nat.mul_le_mul_left q hn
        omega
      have hb' : b = 1 := by omega
      simpa [hb'] using hb
    have hr : k%q=q/2 := by omega
    have hn : k+1 = q*(k/q)+(q/2+1) := by omega
    rw [hn]
    have hsplit : harmonic p 2 (q*(k/q)+(q/2+1)) =
        harmonic p 2 (q*(k/q)) +
          ∑ j ∈ range (q/2+1), inverseWeight p 2 (q*(k/q)+j) :=
      sum_range_add _ _ _
    rw [hsplit]
    apply valGE_add (hb _)
    have hshift := shifted_block (p := p) 2 s (k/q) (q/2+1) hs
    have hhalf := harmonic_square_half (p := p) s hs hp5
    have hsum := valGE_add hshift hhalf
    rwa [sub_add_cancel] at hsum

theorem nat_of_pow_dvd {s L : ℕ} (hL : p^s ∣ L) :
    valGE p (s : ℤ) (L : ℚ) := by
  obtain ⟨a,rfl⟩ := hL
  rw [Nat.cast_mul,Nat.cast_pow]
  simpa only [add_zero] using valGE_mul (padic_power_valuation (p := p) s) (nat_integral a)

private theorem weight_first_pair {j L s : ℕ} (hs : 0 < s) (hj : j ≤ L)
    (hL : p^s ∣ L) :
    valGE p (2*(s : ℤ))
      (inverseWeight p 1 j+inverseWeight p 1 (L-j)+(L : ℚ)*inverseWeight p 2 j) := by
  have hpL : p ∣ L := dvd_trans (dvd_pow_self p hs.ne') hL
  have hiff : p ∣ j ↔ p ∣ L-j := by
    constructor
    · exact Nat.dvd_sub hpL
    · intro h
      have he := Nat.dvd_sub hpL h
      rwa [show L-(L-j)=j by omega] at he
  by_cases h : p ∣ j
  · simp [inverseWeight,h,hiff.mp h,valGE]
  have hj' : ¬p ∣ L-j := fun he => h (hiff.mpr he)
  have hqj : (j : ℚ) ≠ 0 := by exact_mod_cast (fun e => h (e ▸ dvd_zero p) : j ≠ 0)
  have hqj' : ((L-j : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (fun e => hj' (e ▸ dvd_zero p) : L-j ≠ 0)
  have he' : (j : ℚ)+((L-j : ℕ) : ℚ) = (L : ℚ) := by
    exact_mod_cast Nat.add_sub_of_le hj
  simp only [inverseWeight, if_neg h, if_neg hj', pow_one]
  rw [show (j : ℚ)⁻¹+((L-j : ℕ) : ℚ)⁻¹+(L : ℚ)*(j : ℚ)⁻¹^2 =
      (L : ℚ)^2*(j : ℚ)⁻¹^2*((L-j : ℕ) : ℚ)⁻¹ by
    rw [← he']
    field_simp
    ring]
  have hmain := power_valuation (nat_of_pow_dvd hL) 2
  have hrec : valGE p 0 ((j : ℚ)⁻¹^2) := by
    simpa only [mul_zero] using power_valuation (inverse_integral h) 2
  simpa only [Nat.cast_ofNat,add_zero] using
    valGE_mul (valGE_mul hmain hrec) (inverse_integral hj')

/-- First reciprocal moments gain twice the depth of a complete unit block. -/
theorem harmonic_first_bound {s L : ℕ} (hs : 0 < s) (hp5 : 5 ≤ p)
    (hL : p^s ∣ L) : valGE p (2*(s : ℤ)) (harmonic p 1 L) := by
  have hpair := valGE_sum (range (L+1))
    (fun j => inverseWeight p 1 j+inverseWeight p 1 (L-j)+(L : ℚ)*inverseWeight p 2 j)
    (fun j hj => weight_first_pair hs (by have := mem_range.mp hj; omega) hL)
  have hreflect : (∑ j ∈ range (L+1), inverseWeight p 1 (L-j)) =
      harmonic p 1 (L+1) := by
    simpa only [Nat.add_sub_cancel,harmonic] using sum_range_reflect (inverseWeight p 1) (L+1)
  simp only [sum_add_distrib, hreflect, ← mul_sum] at hpair
  change valGE p _ (harmonic p 1 (L+1)+harmonic p 1 (L+1)+(L : ℚ)*harmonic p 2 (L+1)) at hpair
  have h2 := valGE_mul (nat_of_pow_dvd hL) (harmonic_square_prefix s L hp5 (Or.inl hL))
  have he : (s : ℤ)+(s : ℤ)=2*(s : ℤ) := by ring
  rw [he] at h2
  have h := valGE_sub hpair h2
  rw [add_sub_cancel_right, ← two_mul] at h
  have htwo : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have hinv := inverse_integral htwo
  have hh := valGE_mul h hinv
  rw [add_zero, show (2*harmonic p 1 (L+1))*((2 : ℕ) : ℚ)⁻¹ =
      harmonic p 1 (L+1) by norm_num; ring] at hh
  have hw : inverseWeight p 1 L = 0 := by
    simp [inverseWeight, dvd_trans (dvd_pow_self p hs.ne') hL]
  unfold harmonic at *
  rwa [sum_range_succ, hw, add_zero] at hh

/-- Summation by parts reduces a weighted sum to bounds on weighted increments. -/
theorem weighted_sum_of_prefix_bounds (r N : ℕ) (f w : ℕ → ℚ)
    (hf : valGE p 0 (f N))
    (hfull : valGE p (r : ℤ) (∑ j ∈ range (N+1), w j))
    (hΔ : ∀ k < N, valGE p (r : ℤ)
      ((f (k+1)-f k)*(∑ j ∈ range (k+1), w j))) :
    valGE p (r : ℤ) (∑ k ∈ range (N+1), f k*w k) := by
  have he := Finset.sum_range_by_parts f w (N+1)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at he
  rw [he]
  apply valGE_sub (by simpa only [zero_add] using valGE_mul hf hfull)
  exact valGE_sum _ _ (fun k hk => hΔ k (mem_range.mp hk))

#print axioms inverseWeight_periodic
#print axioms harmonic_square_prefix
#print axioms harmonic_moment_bound
#print axioms harmonic_first_bound
#print axioms weighted_sum_of_prefix_bounds

end BalaShiftedBinomial
