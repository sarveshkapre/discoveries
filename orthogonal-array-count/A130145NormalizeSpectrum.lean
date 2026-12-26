module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145NormalizeSpectrum.lean

public import A130145SpectrumSignature
public import A130145CanonicalFeasible

@[expose] public section

namespace A130145

open scoped BigOperators

theorem signedSpectrum_closed {n : ℕ} (u : SpectralData n) (v : Fin 5 → ℤ)
    (c : Equiv.Perm Column) (p : Pattern)
    (hf : ∀ i, v i = highCharacter i p * u.val (extendColumns c i)) :
    ∀ q : Pattern, 0 ≤ rowNumerator n v q ∧ rowNumerator n v q % 4 = 0 := by
  let action := patternAction c (switchesFromPattern p)
  have hrow (q : Pattern) : rowNumerator n v (action q) = rowNumerator n u.val q := by
    unfold rowNumerator
    congr 1
    calc
      _ = ∑ i : Fin 5, highCharacter (extendColumns c i) q * u.val (extendColumns c i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [action, highCharacterAction, switchPatternFrom, hf]
        rcases highCharacterSigns i p with h | h <;> simp [h]
      _ = _ := Fintype.sum_equiv (extendColumns c)
        (fun i => highCharacter (extendColumns c i) q * u.val (extendColumns c i))
        (fun i => highCharacter i q * u.val i) (fun _ => rfl)
  intro q
  rw [← action.apply_symm_apply q, hrow]
  exact u.property _

theorem signProduct_cases (u : Fin 5 → ℤ) : signProduct u = 1 ∨ signProduct u = -1 := by
  unfold signProduct
  let s : Finset (Fin 5) := Finset.univ
  change (∏ i ∈ s, polarity (u i)) = 1 ∨ (∏ i ∈ s, polarity (u i)) = -1
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ht =>
    rw [Finset.prod_insert hi]
    rcases ht with hh | hh <;> rw [hh] <;> by_cases hp : 0 < u i <;> simp [polarity, hp]

def signatureMagnitude (s : SpectrumSignature) (i : Fin 5) : ℕ :=
  Fin.lastCases s.last s.first i

@[simp] theorem signatureMagnitude_first (s : SpectrumSignature) (j : Column) :
    signatureMagnitude s j.castSucc = s.first j := Fin.lastCases_castSucc j

@[simp] theorem signatureMagnitude_last (s : SpectrumSignature) :
    signatureMagnitude s 4 = s.last := by
  change Fin.lastCases s.last s.first (Fin.last 4) = s.last
  exact Fin.lastCases_last

def signPosition (s : SpectrumSignature) : Fin 5 :=
  if s.last ≤ s.first 3 then 4 else 3

/-- The distinguished fifth entry receives the optional positive sign when its
magnitude is minimal. Otherwise the last of the first four entries receives it. -/
def canonicalCoefficients (s : SpectrumSignature) (i : Fin 5) : ℤ :=
  if s.sign = 1 ∧ i = signPosition s then signatureMagnitude s i else -(signatureMagnitude s i : ℤ)

@[simp] theorem canonicalMagnitude (s : SpectrumSignature) (i : Fin 5) :
    (canonicalCoefficients s i).natAbs = signatureMagnitude s i := by
  unfold canonicalCoefficients
  split_ifs <;> simp

theorem onePositiveProduct : ∀ j : Fin 5, (∏ i : Fin 5, if i = j then (1 : ℤ) else -1) = 1 := by
  decide +kernel

theorem allNegativeProduct : (∏ _i : Fin 5, (-1 : ℤ)) = -1 := by
  decide +kernel

theorem canonicalSigns (s : SpectrumSignature) (hs : s.sign = 1 ∨ s.sign = -1)
    (positive : ∀ i, 0 < signatureMagnitude s i) :
    signProduct (canonicalCoefficients s) = s.sign := by
  rcases hs with hs | hs
  · have hp (i : Fin 5) :
        polarity (canonicalCoefficients s i) = if i = signPosition s then 1 else -1 := by
      by_cases hh : i = signPosition s
      · subst i
        simp [canonicalCoefficients, hs, polarity, (positive (signPosition s)).ne']
      · simp [canonicalCoefficients, hs, hh, polarity]
    simp only [signProduct, hp, onePositiveProduct, hs]
  · have hp (i : Fin 5) : polarity (canonicalCoefficients s i) = -1 := by
      have hn : (0 : ℤ) < signatureMagnitude s i := by exact_mod_cast positive i
      simp [canonicalCoefficients, hs, polarity, hn.le]
    simp only [signProduct, hp, allNegativeProduct, hs]

theorem sortedMagnitudes_fixed (f : Column → ℕ) (hf : Antitone f) :
    f ∘ orderMagnitude f = f :=
  Tuple.unique_antitone (orderMagnitude_antitone f)
    (show Antitone (f ∘ (Equiv.refl Column : Column → Column)) from hf)

theorem canonicalSignature (s : SpectrumSignature) (sorted : Antitone s.first)
    (positive : ∀ i, 0 < signatureMagnitude s i) (signs : s.sign = 1 ∨ s.sign = -1) :
    signature (canonicalCoefficients s) = s := by
  have hm : firstMagnitudes (canonicalCoefficients s) = s.first := by
    funext j
    simp [firstMagnitudes]
  apply SpectrumSignature.ext
  · change (firstMagnitudes (canonicalCoefficients s) ∘ orderMagnitude _) = s.first
    rw [hm, sortedMagnitudes_fixed _ sorted]
  · change (canonicalCoefficients s 4).natAbs = s.last
    simp
  · exact canonicalSigns s signs positive

theorem signature_odd {u : Fin 5 → ℤ} (hu : ∀ i, u i % 2 = 1) (i : Fin 5) :
    signatureMagnitude (signature u) i % 2 = 1 := by
  revert i
  apply Fin.lastCases
  · have hi := hu 4
    change (signature u).last % 2 = 1
    change (u 4).natAbs % 2 = 1
    omega
  · intro j
    rw [signatureMagnitude_first]
    let k := (orderMagnitude (firstMagnitudes u) j).castSucc
    change (u k).natAbs % 2 = 1
    have hi := hu k
    omega

theorem signature_fixed_of_canonical {u : Fin 5 → ℤ} (hu : ∀ i, u i % 2 = 1) :
    signature (canonicalCoefficients (signature u)) = signature u := by
  apply canonicalSignature
  · exact orderMagnitude_antitone (firstMagnitudes u)
  · intro i
    have hi := signature_odd hu i
    omega
  · exact signProduct_cases u

noncomputable def normalizeSpectrum {n : ℕ} (u : SpectralData n) (hu : ∀ i, u.val i % 2 = 1) :
    SpectralData n :=
  ⟨canonicalCoefficients (signature u.val), by
    have sig := signature_fixed_of_canonical hu
    obtain ⟨c,p,hh⟩ := orbitOfSignature u.val _ sig.symm
    exact signedSpectrum_closed u _ c p hh⟩

#print axioms signature_fixed_of_canonical
#print axioms normalizeSpectrum

end A130145
