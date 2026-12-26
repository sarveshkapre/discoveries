module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145Spectrum.lean

public import A130145Walsh

@[expose] public section

namespace A130145

open scoped BigOperators

/-- Four times the row count encoded by five scaled J-characteristics. -/
def rowNumerator (n : ℕ) (u : Fin 5 → ℤ) (p : Pattern) : ℤ :=
  2 * (n : ℤ) + 1 + ∑ i, highCharacter i p * u i

/-- The exact excluded spectra are those that would yield a negative or fractional
row count. Every remaining spectrum will be realized below. -/
def SpectralData (n : ℕ) :=
  {u : Fin 5 → ℤ // ∀ p : Pattern, 0 ≤ rowNumerator n u p ∧ rowNumerator n u p % 4 = 0}

theorem fourMulOfDivFour (j : ℤ) (hj : j % 4 = 0) : 4 * (j / 4) = j := by
  omega

theorem spectrumTimesFour {n : ℕ} (h : BalancedHistogram n) (i : Fin 5) :
    4 * (spectrum h i / 4) = spectrum h i :=
  fourMulOfDivFour _ (by have hi := spectrumModEight h i; omega)

theorem fourScaledNumerator {n : ℕ} (h : BalancedHistogram n) (p : Pattern) :
    4 * rowNumerator n (fun i => spectrum h i / 4) p = 16 * (h.count p : ℤ) := by
  rw [reconstructHistogram]
  simp only [rowNumerator, mul_add, Finset.mul_sum, mul_one]
  conv_lhs =>
    arg 2
    arg 2
    intro i
    rw [mul_left_comm, spectrumTimesFour]
  ring

/-- Extract all five scaled J-characteristics from an actual array histogram. -/
def spectralDataOf {n : ℕ} (h : BalancedHistogram n) : SpectralData n :=
  ⟨fun i => spectrum h i / 4, by
    intro p
    have hs := fourScaledNumerator h p
    have hr : rowNumerator n (fun i => spectrum h i / 4) p = 4 * (h.count p : ℤ) := by
      omega
    rw [hr]
    omega⟩

def profile (n : ℕ) (u : Fin 5 → ℤ) (s : Finset Column) : ℤ :=
  (if s = ∅ then 8 * (n : ℤ) + 4 else 0) + ∑ i, if highMask i = s then 4 * u i else 0

theorem highMaskLarge : ∀ i : Fin 5, 3 ≤ (highMask i).card := by
  decide +kernel

theorem highMaskNonempty (i : Fin 5) : highMask i ≠ ∅ := by
  intro hi
  have hh := highMaskLarge i
  simp [hi] at hh

theorem profileEmpty (n : ℕ) (u : Fin 5 → ℤ) :
    profile n u ∅ = 8 * (n : ℤ) + 4 := by
  simp [profile, highMaskNonempty]

theorem profileSmall (n : ℕ) (u : Fin 5 → ℤ) (s : Finset Column)
    (hs : s ≠ ∅) (hl : s.card < 3) : profile n u s = 0 := by
  have h (i : Fin 5) : highMask i ≠ s := by
    intro hi
    have hh := highMaskLarge i
    rw [hi] at hh
    omega
  simp [profile, hs, h]

theorem profileHigh (n : ℕ) (u : Fin 5 → ℤ) (i : Fin 5) :
    profile n u (highMask i) = 4 * u i := by
  simp [profile, highMaskNonempty, highMaskInjective.eq_iff]

theorem profileInverse (n : ℕ) (u : Fin 5 → ℤ) (p : Pattern) :
    ∑ s, character s p * profile n u s = 4 * rowNumerator n u p := by
  have emptyChar : character ∅ p = 1 := by simp [character]
  calc
    _ = (8 * (n : ℤ) + 4) + ∑ s : Finset Column, ∑ i,
        if highMask i = s then character s p * (4 * u i) else 0 := by
      simp only [profile, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, emptyChar, one_mul, Finset.mul_sum]
    _ = (8 * (n : ℤ) + 4) + ∑ i, character (highMask i) p * (4 * u i) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
      simp only [rowNumerator, highCharacter, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i _
        ring

def multiplicity {n : ℕ} (u : SpectralData n) (p : Pattern) : ℕ :=
  (rowNumerator n u.val p / 4).toNat

theorem multiplicityNumerator {n : ℕ} (u : SpectralData n) (p : Pattern) :
    4 * (multiplicity u p : ℤ) = rowNumerator n u.val p := by
  change 4 * ((rowNumerator n u.val p / 4).toNat : ℤ) = _
  have h := u.property p
  omega

theorem walshMultiplicity {n : ℕ} (u : SpectralData n) (s : Finset Column) :
    walsh (fun p => multiplicity u p) s = profile n u.val s := by
  have hh := inverseWalsh (profile n u.val) s
  simp only [profileInverse, ← multiplicityNumerator] at hh
  have scale (p : Pattern) :
      character s p * (4 * (4 * (multiplicity u p : ℤ))) =
        16 * (character s p * multiplicity u p) := by ring
  simp only [walsh, scale, ← Finset.mul_sum] at hh ⊢
  omega

def bitSign (x : Bool) : ℤ := if x then -1 else 1

theorem cellCharacters :
    ∀ (c d : Column) (x y : Bool) (p : Pattern), c ≠ d →
      4 * cell c d x y p = character ∅ p + bitSign x * character {c} p +
        bitSign y * character {d} p + (bitSign x * bitSign y) * character {c,d} p := by
  decide +kernel

theorem smallMasks (c d : Column) (hcd : c ≠ d) :
    ({c} : Finset Column) ≠ ∅ ∧ ({d} : Finset Column) ≠ ∅ ∧ ({c,d} : Finset Column) ≠ ∅ ∧
      ({c} : Finset Column).card < 3 ∧ ({d} : Finset Column).card < 3 ∧
      ({c,d} : Finset Column).card < 3 := by
  simp [Finset.card_insert_of_notMem, hcd]

theorem multiplicityBalance {n : ℕ} (u : SpectralData n)
    (c d : Column) (hcd : c ≠ d) (x y : Bool) :
    ∑ p ∈ Finset.univ.filter (fun p : Pattern => p c = x ∧ p d = y), multiplicity u p =
      2*n+1 := by
  let m : Pattern → ℤ := fun p => multiplicity u p
  obtain ⟨nc, nd, ncd, sc, sd, scd⟩ := smallMasks c d hcd
  have balance :
      4 * (∑ p, cell c d x y p * m p) =
        walsh m ∅ + bitSign x * walsh m {c} + bitSign y * walsh m {d} +
          (bitSign x * bitSign y) * walsh m {c,d} := by
    simp only [walsh, Finset.mul_sum, ← mul_assoc, fun p => cellCharacters c d x y p hcd,
      add_mul, Finset.sum_add_distrib]
  have rhs : 4 * (∑ p, cell c d x y p * m p) = 8 * (n : ℤ) + 4 := by
    simpa only [m, walshMultiplicity, profileEmpty, profileSmall n u.val {c} nc sc,
      profileSmall n u.val {d} nd sd, profileSmall n u.val {c,d} ncd scd,
      mul_zero, add_zero] using balance
  simp only [cell, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, m] at rhs
  have hr :
      ∑ p ∈ Finset.univ.filter (fun p : Pattern => p c = x ∧ p d = y),
        (multiplicity u p : ℤ) = (2 : ℤ) * n + 1 := by omega
  exact_mod_cast hr

/-- Reconstruct the entire histogram and prove all six pairwise balance constraints. -/
def histogramOfSpectrum {n : ℕ} (u : SpectralData n) : BalancedHistogram n where
  count := multiplicity u
  total := by
    have hh := walshMultiplicity u ∅
    simp only [walsh, character, Finset.prod_empty, one_mul, profileEmpty] at hh
    exact_mod_cast hh
  balance := fun c d hcd x y => multiplicityBalance u c d hcd x y

theorem scaledSpectrumOfReconstruction {n : ℕ} (u : SpectralData n) (i : Fin 5) :
    spectrum (histogramOfSpectrum u) i = 4 * u.val i := by
  exact (walshMultiplicity u (highMask i)).trans (profileHigh n u.val i)

theorem equalHistograms {n : ℕ} (a b : BalancedHistogram n)
    (h : a.count = b.count) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Row histograms and feasible integer spectra are equivalent before taking
the quotient by column permutations and level changes. -/
def spectralEquiv (n : ℕ) : BalancedHistogram n ≃ SpectralData n where
  toFun := spectralDataOf
  invFun := histogramOfSpectrum
  left_inv h := by
    apply equalHistograms
    funext p
    have hnum := multiplicityNumerator (spectralDataOf h) p
    change 4 * (multiplicity (spectralDataOf h) p : ℤ) =
      rowNumerator n (fun i => spectrum h i / 4) p at hnum
    have hs := fourScaledNumerator h p
    have result : (multiplicity (spectralDataOf h) p : ℤ) = h.count p := by omega
    exact_mod_cast result
  right_inv u := by
    apply Subtype.ext
    funext i
    change spectrum (histogramOfSpectrum u) i / 4 = u.val i
    rw [scaledSpectrumOfReconstruction]
    omega

#print axioms histogramOfSpectrum
#print axioms spectralEquiv

end A130145
