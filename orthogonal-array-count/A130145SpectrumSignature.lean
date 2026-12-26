module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145SpectrumSignature.lean

public import A130145SpectrumAction
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace A130145

open scoped BigOperators

def polarity (x : ℤ) : ℤ := if 0 < x then 1 else -1

theorem polarityNonzero (x : ℤ) : polarity x ≠ 0 := by
  by_cases h : 0 < x <;> simp [polarity, h]

theorem polarityRecover (x : ℤ) : (x.natAbs : ℤ) * polarity x = x := by
  unfold polarity
  split_ifs with h
  · rw [mul_one, Int.ofNat_natAbs_of_nonneg h.le]
  · rw [mul_neg, mul_one, Int.ofNat_natAbs_of_nonpos (Int.le_of_not_gt h), neg_neg]

def signProduct (u : Fin 5 → ℤ) : ℤ := ∏ i, polarity (u i)

theorem signProductNonzero (u : Fin 5 → ℤ) : signProduct u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => polarityNonzero (u i))

theorem parityProduct :
    ∀ signs : Fin 5 → Bool, (∏ i, (if signs i then (-1 : ℤ) else 1)) = 1 ↔ evenSigns signs := by
  unfold evenSigns
  decide +kernel

theorem signFactor (x y : ℤ) :
    polarity y = (if polarity x ≠ polarity y then -1 else 1) * polarity x := by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> simp [polarity, hx, hy]

/-- Matching magnitudes and the total sign yield an allowed collection of level
changes. The five signs must change in an even number of positions. -/
theorem levelChangesOfSignature (u v : Fin 5 → ℤ)
    (mags : ∀ i, (v i).natAbs = (u i).natAbs) (signs : signProduct v = signProduct u) :
    ∃ p : Pattern, ∀ i, v i = highCharacter i p * u i := by
  let flip (i : Fin 5) := decide (polarity (u i) ≠ polarity (v i))
  have factor (i : Fin 5) :
      polarity (v i) = (if flip i then -1 else 1) * polarity (u i) := by
    simpa [flip] using signFactor (u i) (v i)
  have prodEq : signProduct v =
      (∏ i, (if flip i then (-1 : ℤ) else 1)) * signProduct u := by
    simp only [signProduct, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => factor i
  rw [signs, ← one_mul (signProduct u)] at prodEq
  have prodFlip : (∏ i, (if flip i then (-1 : ℤ) else 1)) = 1 := by
    apply mul_right_cancel₀ (signProductNonzero u)
    simpa only [one_mul] using prodEq.symm
  have even : evenSigns flip := (parityProduct flip).mp prodFlip
  refine ⟨patternFromSigns flip, fun i => ?_⟩
  calc
    v i = ((v i).natAbs : ℤ) * polarity (v i) := (polarityRecover (v i)).symm
    _ = highCharacter i (patternFromSigns flip) * (((u i).natAbs : ℤ) * polarity (u i)) := by
      rw [mags i, factor i, characterOfSigns flip even i]
      ac_rfl
    _ = _ := by rw [polarityRecover]

theorem highCharacterSigns :
    ∀ (i : Fin 5) (p : Pattern), highCharacter i p = 1 ∨ highCharacter i p = -1 := by
  decide +kernel

theorem highCharacterProduct : ∀ p : Pattern, (∏ i, highCharacter i p) = 1 := by
  decide +kernel

theorem polarityOfFlip (p : Pattern) (i : Fin 5) (x : ℤ) (hx : x ≠ 0) :
    polarity (highCharacter i p * x) = highCharacter i p * polarity x := by
  rcases highCharacterSigns i p with h | h
  · simp [h]
  · rw [h, neg_one_mul, neg_one_mul]
    by_cases hp : 0 < x
    · have hn : ¬0 < -x := by omega
      simp [polarity, hp]
      omega
    · have hn : 0 < -x := by omega
      simp [polarity, hp]
      omega

theorem absOfFlip (p : Pattern) (i : Fin 5) (x : ℤ) :
    (highCharacter i p * x).natAbs = x.natAbs := by
  rcases highCharacterSigns i p with h | h <;> simp [h]

def firstMagnitudes (u : Fin 5 → ℤ) : Column → ℕ := fun j => (u j.castSucc).natAbs

structure SpectrumSignature where
  first : Column → ℕ
  last : ℕ
  sign : ℤ

theorem SpectrumSignature.ext {s t : SpectrumSignature} (hfirst : s.first = t.first)
    (hlast : s.last = t.last) (hsign : s.sign = t.sign) : s = t := by
  cases s
  cases t
  simp_all

/-- Sort the four magnitudes in descending order using the dual order. -/
noncomputable def orderMagnitude (f : Column → ℕ) : Equiv.Perm Column :=
  Tuple.sort (α := OrderDual ℕ) f

theorem orderMagnitude_antitone (f : Column → ℕ) :
    Antitone (f ∘ orderMagnitude f) :=
  Tuple.monotone_sort (α := OrderDual ℕ) f

theorem reordered_magnitude {f : Column → ℕ} {τ : Equiv.Perm Column} :
    (f ∘ τ) ∘ orderMagnitude (f ∘ τ) = f ∘ orderMagnitude f :=
  Tuple.comp_perm_comp_sort_eq_comp_sort (α := OrderDual ℕ) (f := f) (σ := τ)

noncomputable def signature (u : Fin 5 → ℤ) : SpectrumSignature :=
  ⟨firstMagnitudes u ∘ orderMagnitude (firstMagnitudes u), (u 4).natAbs, signProduct u⟩

theorem signProductPerm (u : Fin 5 → ℤ) (c : Equiv.Perm Column) :
    signProduct (fun i => u (extendColumns c i)) = signProduct u :=
  Fintype.prod_equiv (extendColumns c) _ _ (fun _ => rfl)

theorem orbitOfSignature (u v : Fin 5 → ℤ) (h : signature u = signature v) :
    ∃ (c : Equiv.Perm Column) (p : Pattern), ∀ i,
      v i = highCharacter i p * u (extendColumns c i) := by
  let c := (orderMagnitude (firstMagnitudes v)).symm.trans (orderMagnitude (firstMagnitudes u))
  have hm (j : Column) : firstMagnitudes v j = firstMagnitudes u (c j) := by
    have e := congrFun (congrArg SpectrumSignature.first h)
      ((orderMagnitude (firstMagnitudes v)).symm j)
    simpa [signature, c] using e.symm
  have last : (v 4).natAbs = (u 4).natAbs := (congrArg SpectrumSignature.last h).symm
  have mags (i : Fin 5) : (v i).natAbs = (u (extendColumns c i)).natAbs := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [show Fin.last 4 = (4 : Fin 5) from rfl, extendColumnsLast] using last
    · rw [extendColumnsCast]
      exact hm j
  have signs : signProduct v = signProduct (fun i => u (extendColumns c i)) :=
    (congrArg SpectrumSignature.sign h).symm.trans (signProductPerm u c).symm
  obtain ⟨p, hp⟩ := levelChangesOfSignature _ v mags signs
  exact ⟨c, p, hp⟩

theorem signatureOfOrbit (u v : Fin 5 → ℤ) (hn : ∀ i, u i ≠ 0)
    (c : Equiv.Perm Column) (p : Pattern)
    (h : ∀ i, v i = highCharacter i p * u (extendColumns c i)) :
    signature u = signature v := by
  apply SpectrumSignature.ext
  · have mags : firstMagnitudes v = firstMagnitudes u ∘ c := by
      funext j
      change (v j.castSucc).natAbs = (u (c j).castSucc).natAbs
      rw [h, absOfFlip, extendColumnsCast]
    change (firstMagnitudes u ∘ orderMagnitude (firstMagnitudes u)) =
      (firstMagnitudes v ∘ orderMagnitude (firstMagnitudes v))
    rw [mags, reordered_magnitude]
  · change (u 4).natAbs = (v 4).natAbs
    rw [h, absOfFlip, extendColumnsLast]
  · change signProduct u = signProduct v
    symm
    calc
      _ = (∏ i, highCharacter i p) * signProduct (fun i => u (extendColumns c i)) := by
        simp only [signProduct, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [h, polarityOfFlip p i _ (hn _)]
      _ = _ := by rw [highCharacterProduct, one_mul, signProductPerm]

theorem scaledSpectrumOdd {n : ℕ} (h : BalancedHistogram n) (i : Fin 5) :
    (spectralDataOf h).val i % 2 = 1 := by
  change (spectrum h i / 4) % 2 = 1
  have h8 := spectrumModEight h i
  omega

/-- The complete invariants of array isomorphism are the sorted first four
magnitudes, the last magnitude, and the product of the five signs. -/
theorem arrayIso_iff_signature {n : ℕ} (a b : OrthogonalArray n) :
    ArrayIso a b ↔ signature (spectralDataOf (histogram a)).val =
      signature (spectralDataOf (histogram b)).val := by
  rw [arrayIso_iff_spectrum]
  constructor
  · rintro ⟨c,p,h⟩
    have nz (i : Fin 5) : (spectralDataOf (histogram a)).val i ≠ 0 := by
      have odd := scaledSpectrumOdd (histogram a) i
      omega
    exact signatureOfOrbit _ _ nz c p h
  · exact orbitOfSignature _ _

#print axioms arrayIso_iff_signature

end A130145
