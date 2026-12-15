import Mathlib

namespace PathWordCartier

open MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- Every nonzero coefficient has each coordinate at most `bound`. -/
def InBox (bound : ℕ) (f : MvPowerSeries σ R) : Prop :=
  ∀ (m : σ →₀ ℕ) (i : σ), bound < m i → coeff m f = 0

theorem InBox.zero (bound : ℕ) : InBox bound (0 : MvPowerSeries σ R) := by
  intro m i hi
  exact map_zero _

theorem InBox.one : InBox 0 (1 : MvPowerSeries σ R) := by
  classical
  intro m i hi
  rw [coeff_one, if_neg]
  intro h
  simp [h] at hi

theorem InBox.add {a : ℕ} {f g : MvPowerSeries σ R}
    (hf : InBox a f) (hg : InBox a g) : InBox a (f + g) := by
  intro m i hi
  rw [map_add, hf m i hi, hg m i hi, add_zero]

theorem InBox.sub {a : ℕ} {f g : MvPowerSeries σ R}
    (hf : InBox a f) (hg : InBox a g) : InBox a (f - g) := by
  intro m i hi
  rw [map_sub, hf m i hi, hg m i hi, sub_zero]

theorem InBox.mul {a b : ℕ} {f g : MvPowerSeries σ R}
    (hf : InBox a f) (hg : InBox b g) : InBox (a + b) (f * g) := by
  classical
  intro m i hi
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro uv huv
  have hs := congrArg (fun m : σ →₀ ℕ => m i) (Finset.HasAntidiagonal.mem_antidiagonal.mp huv)
  change uv.1 i + uv.2 i = m i at hs
  by_cases hu : a < uv.1 i
  · rw [hf _ _ hu, zero_mul]
  · have hv : b < uv.2 i := by omega
    rw [hg _ _ hv, mul_zero]

theorem InBox.pow {a : ℕ} {f : MvPowerSeries σ R}
    (hf : InBox a f) (n : ℕ) : InBox (a * n) (f ^ n) := by
  induction n with
  | zero => simpa using (InBox.one (σ := σ) (R := R))
  | succ n ih => simpa [Nat.mul_succ, pow_succ] using ih.mul hf

/-- Retain only the coefficients whose indices are coordinatewise divisible. -/
noncomputable def cartier (q : ℕ) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun m => coeff (q • m) f

@[simp] theorem coeff_cartier (q : ℕ) (m : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff m (cartier q f) = coeff (q • m) f := rfl

theorem InBox.cartier {q t : ℕ} {f : MvPowerSeries σ R} (hq : 0 < q)
    (hf : InBox (q * t) f) : InBox t (cartier q f) := by
  intro m i hi
  rw [coeff_cartier]
  apply hf _ i
  simpa [Finsupp.smul_apply, smul_eq_mul] using Nat.mul_lt_mul_of_pos_left hi hq

theorem InBox.expand {q a : ℕ} {f : MvPowerSeries σ R} (hq : q ≠ 0)
    (hf : InBox a f) : InBox (q * a) (f.expand q hq) := by
  intro m i hi
  by_contra hn
  have hs : m ∈ (f.expand q hq).support := hn
  rw [support_expand] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  simp only [Finsupp.smul_apply, smul_eq_mul] at hi
  have ha : a < u i := Nat.lt_of_mul_lt_mul_left hi
  exact hu (hf _ _ ha)

private theorem smul_divide (q : ℕ) (m : σ →₀ ℕ) (hd : ∀ i, q ∣ m i) :
    q • (m.mapRange (fun n => n / q) (Nat.zero_div q)) = m := by
  ext i
  simpa [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply] using
    Nat.mul_div_cancel' (hd i)

/-- Extraction commutes with multiplication by a series in the scaled variables. -/
theorem cartier_mul_expand (q : ℕ) (hq : q ≠ 0) (f g : MvPowerSeries σ R) :
    cartier q (f * g.expand q hq) = cartier q f * g := by
  classical
  ext m
  rw [coeff_cartier, coeff_mul, coeff_mul]
  let scale : ((σ →₀ ℕ) × (σ →₀ ℕ)) ↪ ((σ →₀ ℕ) × (σ →₀ ℕ)) :=
    ⟨fun uv => (q • uv.1, q • uv.2), fun _ _ h =>
      Prod.ext (nsmul_right_injective hq (congrArg Prod.fst h))
        (nsmul_right_injective hq (congrArg Prod.snd h))⟩
  let scaled := (Finset.HasAntidiagonal.antidiagonal m).map scale
  have hsubset : scaled ⊆ Finset.HasAntidiagonal.antidiagonal (q • m) := by
    intro uv huv
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_map.mp huv
    change (q • ab.1, q • ab.2) ∈ Finset.HasAntidiagonal.antidiagonal (q • m)
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← smul_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hab]
  calc
    _ = ∑ uv ∈ scaled, coeff uv.1 f * coeff uv.2 (g.expand q hq) := by
      symm
      apply Finset.sum_subset hsubset
      intro uv huv hmissing
      have hd : (g.expand q hq).coeff uv.2 = 0 := by
        by_contra hn
        have hsup : uv.2 ∈ (g.expand q hq).support := hn
        rw [support_expand] at hsup
        obtain ⟨b, hb, heq⟩ := hsup
        change q • b = uv.2 at heq
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        have hdiv : ∀ i, q ∣ uv.1 i := by
          intro i
          have hcoord := congrArg (fun m : σ →₀ ℕ => m i) hsum
          have hcoord₂ := congrArg (fun m : σ →₀ ℕ => m i) heq
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hcoord hcoord₂
          have hdecomp : q * m i = uv.1 i + q * b i := by omega
          have hsumDvd : q ∣ uv.1 i + q * b i := hdecomp ▸ dvd_mul_right q (m i)
          exact (Nat.dvd_add_iff_left (dvd_mul_right q (b i))).2 hsumDvd
        let a := uv.1.mapRange (fun n => n / q) (Nat.zero_div q)
        have ha : q • a = uv.1 := smul_divide q uv.1 hdiv
        have hab : a + b = m := by
          apply nsmul_right_injective hq
          change q • (a + b) = q • m
          rwa [smul_add, ha, heq]
        apply hmissing
        exact Finset.mem_map.mpr ⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.mpr hab, Prod.ext ha heq⟩
      rw [hd, mul_zero]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro uv huv
      change coeff (q • uv.1) f * coeff (q • uv.2) (g.expand q hq) =
        coeff (q • uv.1) f * coeff uv.2 g
      rw [coeff_expand_smul]

/-- Clearing the scaled denominator leaves a numerator in a finite exponent box. -/
private theorem bounded_remainder (q : ℕ) (hq : 0 < q)
    {D N F : MvPowerSeries σ R} (hD : InBox 1 D) (hN : InBox 1 N)
    (hF : F * D = N) (t : ℕ) :
    InBox (q * t) (F * (D.expand q hq.ne') ^ t - F * (D.expand q hq.ne' - D ^ q) ^ t) := by
  let B := D.expand q hq.ne'
  let E := B - D ^ q
  change InBox (q * t) (F * B ^ t - F * E ^ t)
  have hB : InBox q B := by simpa [B] using hD.expand hq.ne'
  have hE : InBox q E := hB.sub (by simpa using hD.pow q)
  have hFD : F * D ^ q = N * D ^ (q - 1) := by
    have hexp : q - 1 + 1 = q := by omega
    have hpow : D ^ q = D ^ (q - 1) * D := by rw [← pow_succ, hexp]
    calc
      F * D ^ q = (F * D) * D ^ (q - 1) := by rw [hpow]; ring
      _ = _ := by rw [hF]
  have hstart : InBox q (N * D ^ (q - 1)) := by
    have hexp : 1 + 1 * (q - 1) = q := by omega
    simpa only [hexp] using hN.mul (hD.pow (q - 1))
  induction t with
  | zero => simpa using (InBox.zero (σ := σ) (R := R) 0)
  | succ t ih =>
    rw [Nat.mul_succ]
    have hsplit : F * B ^ (t + 1) - F * E ^ (t + 1) =
        (F * B ^ t - F * E ^ t) * B + E ^ t * (N * D ^ (q - 1)) := by
      rw [← hFD, pow_succ B, pow_succ E]
      dsimp [E]
      ring
    rw [hsplit]
    exact (ih.mul hB).add ((hE.pow t).mul hstart)

theorem cartier_mul_denominator_in_box (q : ℕ) (hq : 0 < q)
    {D N F : MvPowerSeries σ R} (hD : InBox 1 D) (hN : InBox 1 N)
    (hF : F * D = N) (t : ℕ) (hnil : (D.expand q hq.ne' - D ^ q) ^ t = 0) :
    InBox t (cartier q F * D ^ t) := by
  have h := bounded_remainder q hq hD hN hF t
  rw [hnil, mul_zero, sub_zero, ← map_pow] at h
  simpa only [cartier_mul_expand q hq.ne'] using (InBox.cartier hq h)

/-- For two scales, agreement inside the exponent box implies agreement everywhere. -/
theorem cartier_eq_of_agree_in_box (q v : ℕ) (hq : 0 < q) (hv : 0 < v)
    {D N F : MvPowerSeries σ R} (hD : InBox 1 D) (hN : InBox 1 N)
    (hunit : IsUnit (constantCoeff D)) (hF : F * D = N) (t : ℕ)
    (hq_nil : (D.expand q hq.ne' - D ^ q) ^ t = 0)
    (hv_nil : (D.expand v hv.ne' - D ^ v) ^ t = 0)
    (hcheck : ∀ m : σ →₀ ℕ, (∀ i, m i ≤ t) → coeff (q • m) F = coeff (v • m) F) :
    cartier q F = cartier v F := by
  classical
  have hprod : cartier q F * D ^ t = cartier v F * D ^ t := by
    ext m
    by_cases hm : ∀ i, m i ≤ t
    · simp only [coeff_mul, coeff_cartier]
      apply Finset.sum_congr rfl
      intro uv huv
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      have hleft : ∀ i, uv.1 i ≤ t := by
        intro i
        have hi := congrArg (fun a : σ →₀ ℕ => a i) hsum
        change uv.1 i + uv.2 i = m i at hi
        exact (Nat.le.intro hi).trans (hm i)
      rw [hcheck _ hleft]
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      rw [cartier_mul_denominator_in_box q hq hD hN hF t hq_nil m i hi,
        cartier_mul_denominator_in_box v hv hD hN hF t hv_nil m i hi]
  obtain ⟨u, hu⟩ := (MvPowerSeries.isUnit_iff_constantCoeff.mpr hunit).pow t
  rw [← hu] at hprod
  have hc := congrArg (fun f : MvPowerSeries σ R => f * (↑u⁻¹ : MvPowerSeries σ R)) hprod
  simpa only [mul_assoc, Units.mul_inv, mul_one] using hc

/-- Over the prime power ring, the Frobenius defect is killed by the precision. -/
theorem scaled_defect_pow_zero (p t u : ℕ) [hp : Fact p.Prime] (ht : 0 < t)
    (D : MvPowerSeries σ (ZMod (p ^ t))) :
    (D.expand (p ^ u) (pow_ne_zero _ hp.out.ne_zero) - D ^ (p ^ u)) ^ t = 0 := by
  let _ : NeZero (p ^ t) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let reduction : ZMod (p ^ t) →+* ZMod p := ZMod.castHom (dvd_pow_self p ht.ne') _
  let q := p ^ u
  have hq : q ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  let E := D.expand q hq - D ^ q
  have hFrob (L : MvPowerSeries σ (ZMod p)) : L.expand q hq = L ^ q := by
    calc
      L.expand q hq = (L.expand q hq).map (iterateFrobenius (ZMod p) p u) := by
        ext m
        rw [MvPowerSeries.coeff_map, iterateFrobenius_def, ZMod.pow_card_pow]
      _ = L ^ q := MvPowerSeries.map_iterateFrobenius_expand p hp.out.ne_zero L u
  have hred : E.map reduction = 0 := by
    calc
      _ = (D.map reduction).expand q hq - (D.map reduction) ^ q := by
        simp only [E, map_sub, map_pow, MvPowerSeries.map_expand]
      _ = 0 := sub_eq_zero.mpr (hFrob _)
  have hdiv (m : σ →₀ ℕ) : p ∣ (coeff m E).val := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    have hm := congrArg (coeff m) hred
    rw [MvPowerSeries.coeff_map, map_zero] at hm
    rwa [← ZMod.natCast_zmod_val (coeff m E), map_natCast] at hm
  let H : MvPowerSeries σ (ZMod (p ^ t)) := fun m => ((coeff m E).val / p : ℕ)
  have hfactor : E = C (p : ZMod (p ^ t)) * H := by
    ext m
    rw [coeff_C_mul]
    change coeff m E = (p : ZMod (p ^ t)) * ((coeff m E).val / p : ℕ)
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdiv m), ZMod.natCast_zmod_val]
  change E ^ t = 0
  have hcast : (p : ZMod (p ^ t)) ^ t = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hfactor, mul_pow, ← map_pow, hcast, map_zero, zero_mul]

/-- The full finite-box criterion, specialized to powers of a prime. -/
theorem prime_power_cartier_eq_of_agree_in_box (p t a b : ℕ) [hp : Fact p.Prime]
    (ht : 0 < t) {D N F : MvPowerSeries σ (ZMod (p ^ t))}
    (hD : InBox 1 D) (hN : InBox 1 N) (hunit : IsUnit (constantCoeff D))
    (hF : F * D = N)
    (hcheck : ∀ m : σ →₀ ℕ, (∀ i, m i ≤ t) →
      coeff (p ^ a • m) F = coeff (p ^ b • m) F) :
    cartier (p ^ a) F = cartier (p ^ b) F :=
  cartier_eq_of_agree_in_box _ _ (pow_pos hp.out.pos _) (pow_pos hp.out.pos _)
    hD hN hunit hF t (scaled_defect_pow_zero p t a ht D)
    (scaled_defect_pow_zero p t b ht D) hcheck

/-- At a corner of an exponent box, every factor is at the matching corner. -/
theorem coeff_mul_corner {a b : ℕ} {f g : MvPowerSeries σ R}
    (hf : InBox a f) (hg : InBox b g) (m : σ →₀ ℕ) (hm : ∀ i, m i ≤ 1) :
    coeff ((a + b) • m) (f * g) = coeff (a • m) f * coeff (b • m) g := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_single (a • m, b • m) ?_ ?_
  · intro uv huv hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    by_cases hu : ∃ i, a < uv.1 i
    · obtain ⟨i, hi⟩ := hu
      rw [hf _ i hi, zero_mul]
    · by_cases hv : ∃ i, b < uv.2 i
      · obtain ⟨i, hi⟩ := hv
        rw [hg _ i hi, mul_zero]
      · push Not at hu hv
        exfalso
        apply hne
        have hcorner (i : σ) : uv.1 i = a * m i ∧ uv.2 i = b * m i := by
          have hi := congrArg (fun s : σ →₀ ℕ => s i) hs
          change uv.1 i + uv.2 i = ((a + b) • m) i at hi
          rw [Finsupp.smul_apply, smul_eq_mul] at hi
          have hm₂ := hm i
          have hu₂ := hu i
          have hv₂ := hv i
          interval_cases m i <;> simp at hi ⊢ <;> omega
        exact Prod.ext (Finsupp.ext fun i => by
          simpa [Finsupp.smul_apply, smul_eq_mul] using (hcorner i).1)
          (Finsupp.ext fun i => by
          simpa [Finsupp.smul_apply, smul_eq_mul] using (hcorner i).2)
  · intro hmissing
    exfalso
    apply hmissing
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact (add_nsmul m a b).symm

theorem coeff_pow_corner {D : MvPowerSeries σ R} (hD : InBox 1 D)
    (m : σ →₀ ℕ) (hm : ∀ i, m i ≤ 1) (n : ℕ) :
    coeff (n • m) (D ^ n) = coeff m D ^ n := by
  classical
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    have hpow : InBox n (D ^ n) := by simpa using hD.pow n
    simpa only [one_nsmul, pow_succ, ih] using coeff_mul_corner hpow hD m hm

/-- A squarefree numerator survives Cartier extraction if its support avoids
the zero squarefree coefficients of the denominator. -/
theorem prime_cartier_fixed_of_principal_support (p : ℕ) [hp : Fact p.Prime]
    {D N F : MvPowerSeries σ (ZMod p)}
    (hD : InBox 1 D) (hN : InBox 1 N) (hunit : IsUnit (constantCoeff D))
    (hF : F * D = N)
    (hsupport : ∀ m : σ →₀ ℕ, (∀ i, m i ≤ 1) →
      coeff m D = 0 → coeff m N = 0) :
    cartier p F = F := by
  classical
  have hFrob : D.expand p hp.out.ne_zero = D ^ p := by
    simpa using (MvPowerSeries.map_frobenius_expand (σ := σ) (R := ZMod p)
      p hp.out.ne_zero (f := D))
  have hq : p - 1 + 1 = p := by have := hp.out.pos; omega
  have hR : F * D ^ p = D ^ (p - 1) * N := by
    have hpow : D ^ p = D ^ (p - 1) * D := by rw [← pow_succ, hq]
    calc
      _ = D ^ (p - 1) * (F * D) := by rw [hpow]; ring
      _ = _ := by rw [hF]
  have hbounded : InBox p (D ^ (p - 1) * N) := by
    have hpow : InBox (p - 1) (D ^ (p - 1)) := by simpa using hD.pow (p - 1)
    simpa only [hq] using hpow.mul hN
  have hcoeff : cartier p (D ^ (p - 1) * N) = N := by
    ext m
    by_cases hm : ∀ i, m i ≤ 1
    · have hpow : InBox (p - 1) (D ^ (p - 1)) := by simpa using hD.pow (p - 1)
      have hc := coeff_mul_corner hpow hN m hm
      rw [hq, one_nsmul, coeff_pow_corner hD m hm] at hc
      rw [coeff_cartier, hc]
      by_cases hz : coeff m D = 0
      · rw [hsupport _ hm hz, mul_zero]
      · rw [ZMod.pow_card_sub_one_eq_one hz, one_mul]
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      rw [InBox.cartier hp.out.pos (by simpa using hbounded) m i hi, hN m i hi]
  have hprod : cartier p F * D = F * D := by
    rw [← cartier_mul_expand p hp.out.ne_zero, hFrob, hR, hcoeff, hF]
  obtain ⟨u, hu⟩ := MvPowerSeries.isUnit_iff_constantCoeff.mpr hunit
  rw [← hu] at hprod
  have hc := congrArg (fun f : MvPowerSeries σ (ZMod p) => f * (↑u⁻¹ : MvPowerSeries σ (ZMod p))) hprod
  simpa only [mul_assoc, Units.mul_inv, mul_one] using hc

end PathWordCartier

#print axioms PathWordCartier.prime_power_cartier_eq_of_agree_in_box
#print axioms PathWordCartier.prime_cartier_fixed_of_principal_support
