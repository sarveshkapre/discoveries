module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145CanonicalForm.lean

public import A130145NormalizeSpectrum
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace A130145

open scoped BigOperators

theorem highAtZero : ∀ i : Fin 5, highCharacter i (fun _ => false) = 1 := by
  decide +kernel

def baseline (n : ℕ) (u : Fin 5 → ℤ) : ℤ :=
  (2 : ℤ) * n + 3 + ∑ i, u i

def tupleOfSpectrum (n : ℕ) (u : Fin 5 → ℤ) : SignedTuple :=
  ⟨u 0, u 1, u 2, u 3, u 4, (baseline n u / 4).toNat⟩

@[simp] theorem tupleOfSpectrum_coeffs (n : ℕ) (u : Fin 5 → ℤ) :
    (tupleOfSpectrum n u).coeffs = u := by
  funext i
  fin_cases i <;> rfl

theorem canonicalOdd (s : SpectrumSignature) (hs : ∀ i, signatureMagnitude s i % 2 = 1)
    (i : Fin 5) : canonicalCoefficients s i % 2 = 1 := by
  have hh := hs i
  unfold canonicalCoefficients
  split_ifs <;> omega

theorem magnitude0 (s : SpectrumSignature) : signatureMagnitude s 0 = s.first 0 :=
  signatureMagnitude_first s 0

theorem magnitude1 (s : SpectrumSignature) : signatureMagnitude s 1 = s.first 1 :=
  signatureMagnitude_first s 1

theorem magnitude2 (s : SpectrumSignature) : signatureMagnitude s 2 = s.first 2 :=
  signatureMagnitude_first s 2

theorem magnitude3 (s : SpectrumSignature) : signatureMagnitude s 3 = s.first 3 :=
  signatureMagnitude_first s 3

theorem baseline_valid {n : ℕ} (u : SpectralData (n+1)) :
    0 ≤ baseline n u.val ∧ baseline n u.val % 4 = 0 := by
  have hz := u.property (fun _ => false)
  have eq : rowNumerator (n+1) u.val (fun _ => false) = baseline n u.val := by
    simp only [rowNumerator, baseline, highAtZero, one_mul, Nat.cast_add, Nat.cast_one]
    ring
  rwa [eq] at hz

theorem tuple_baseline {n : ℕ} (u : SpectralData (n+1)) :
    let t := tupleOfSpectrum n u.val
    ((2 : ℤ) * n + 3) + t.a+t.b+t.c+t.d+t.e = 4*t.k := by
  let t := tupleOfSpectrum n u.val
  have h := baseline_valid u
  have sumEq := sumTupleCoeffs t
  rw [tupleOfSpectrum_coeffs] at sumEq
  have check : baseline n u.val = 4 * (((baseline n u.val / 4).toNat : ℕ) : ℤ) := by
    omega
  change ((2 : ℤ) * n + 3) + t.a+t.b+t.c+t.d+t.e =
    4 * ((baseline n u.val / 4).toNat : ℤ)
  change (2 : ℤ) * n + 3 + ∑ i, u.val i =
    4 * ((baseline n u.val / 4).toNat : ℤ) at check
  omega

set_option maxHeartbeats 1600000 in
theorem canonical_order_range {n : ℕ} (s : SpectrumSignature)
    (sorted : Antitone s.first) (odd : ∀ i, signatureMagnitude s i % 2 = 1)
    (u : SpectralData (n+1)) (coeff : u.val = canonicalCoefficients s) :
    let t := tupleOfSpectrum n u.val
    t.a.natAbs ≤ 2*n+1 ∧ t.b.natAbs ≤ 2*n+1 ∧ t.c.natAbs ≤ 2*n+1 ∧
    t.d.natAbs ≤ 2*n+1 ∧ t.e.natAbs ≤ 2*n+1 ∧
    t.a ≤ t.b ∧ t.b ≤ t.c ∧
    ((t.c ≤ t.d ∧ t.d ≤ -(t.e.natAbs : ℤ)) ∨
      (t.c ≤ -(t.d.natAbs : ℤ) ∧ t.e ≤ -(t.d.natAbs : ℤ)-2)) := by
  have hbase := tuple_baseline u
  have h01 : s.first 1 ≤ s.first 0 := sorted (by decide : (0 : Column) ≤ 1)
  have h12 : s.first 2 ≤ s.first 1 := sorted (by decide : (1 : Column) ≤ 2)
  have h23 : s.first 3 ≤ s.first 2 := sorted (by decide : (2 : Column) ≤ 3)
  have ho0 := odd 0
  have ho1 := odd 1
  have ho2 := odd 2
  have ho3 := odd 3
  have ho4 := odd 4
  simp only [magnitude0, magnitude1, magnitude2, magnitude3, signatureMagnitude_last] at ho0 ho1 ho2 ho3 ho4
  change ((2 : ℤ) * n + 3) + u.val 0 + u.val 1 + u.val 2 + u.val 3 + u.val 4 =
    4 * ((tupleOfSpectrum n u.val).k : ℤ) at hbase
  generalize hk : (tupleOfSpectrum n u.val).k = k at hbase
  rw [coeff] at hbase ⊢
  by_cases hm : s.last ≤ s.first 3 <;> by_cases hp : s.sign = 1 <;>
    simp [tupleOfSpectrum, canonicalCoefficients, signPosition, hm, hp,
      magnitude0, magnitude1, magnitude2, magnitude3] at hbase ⊢ <;> omega

/-- The chosen spectral representative gives a valid Stufken–Tang tuple,
including the original magnitude bounds and the integral padding. -/
noncomputable def canonicalTuple {n : ℕ} (u : SpectralData (n+1))
    (odd : ∀ i, u.val i % 2 = 1) : {t : SignedTuple // t.valid n} := by
  let v := normalizeSpectrum u odd
  let t := tupleOfSpectrum n v.val
  have tOdd (i : Fin 5) : t.coeffs i % 2 = 1 := by
    dsimp only [t]
    rw [tupleOfSpectrum_coeffs]
    exact canonicalOdd (signature u.val) (signature_odd odd) i
  have hor := canonical_order_range (signature u.val)
    (orderMagnitude_antitone (firstMagnitudes u.val))
    (signature_odd odd) v rfl
  have hb := tuple_baseline v
  refine ⟨t, ?_⟩
  rcases hor with ⟨r₀,r₁,r₂,r₃,r₄,o₀,o₁,oo⟩
  exact ⟨tOdd 0,tOdd 1,tOdd 2,tOdd 3,tOdd 4,r₀,r₁,r₂,r₃,r₄,hb,o₀,o₁,oo⟩

theorem canonicalTuple_signature {n : ℕ} (u : SpectralData (n+1))
    (odd : ∀ i, u.val i % 2 = 1) : signature (canonicalTuple u odd).val.coeffs = signature u.val := by
  change signature (tupleOfSpectrum n (normalizeSpectrum u odd).val).coeffs = _
  rw [tupleOfSpectrum_coeffs]
  exact signature_fixed_of_canonical odd

#print axioms canonicalTuple_signature

end A130145
