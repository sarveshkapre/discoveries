module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145SpectrumAction.lean

public import A130145Spectrum
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace A130145

open scoped BigOperators

/-- A column permutation moves the four complementary characters and fixes the
character of the full set of columns. -/
def extendColumns (c : Equiv.Perm Column) : Equiv.Perm (Fin 5) where
  toFun := Fin.lastCases (Fin.last 4) (fun j => (c j).castSucc)
  invFun := Fin.lastCases (Fin.last 4) (fun j => (c.symm j).castSucc)
  left_inv i := Fin.lastCases (by simp only [Fin.lastCases_last]) (fun _ => by simp) i
  right_inv i := Fin.lastCases (by simp only [Fin.lastCases_last]) (fun _ => by simp) i

@[simp] theorem extendColumnsCast (c : Equiv.Perm Column) (j : Column) :
    extendColumns c j.castSucc = (c j).castSucc := by
  simp only [extendColumns, Equiv.coe_fn_mk, Fin.lastCases_castSucc]

@[simp] theorem extendColumnsLast (c : Equiv.Perm Column) : extendColumns c 4 = 4 := by
  change Fin.lastCases (Fin.last 4) (fun j => (c j).castSucc) (Fin.last 4) = Fin.last 4
  exact Fin.lastCases_last

theorem mappedHighMask :
    ∀ (c : Equiv.Perm Column) (i : Fin 5),
      (highMask i).map c.toEmbedding = highMask (extendColumns c i) := by
  decide +kernel

def levelSign (b : Bool) : ℤ := if b then -1 else 1

theorem permutedLevelSign :
    ∀ (s : Equiv.Perm Bool) (b : Bool),
      levelSign (s b) = levelSign (s false) * levelSign b := by
  decide +kernel

def switchPattern (s : Column → Equiv.Perm Bool) : Pattern := fun j => s j false

def switchesFromPattern (p : Pattern) (j : Column) : Equiv.Perm Bool :=
  if p j then Equiv.swap false true else Equiv.refl _

@[simp] theorem switchPatternFrom (p : Pattern) : switchPattern (switchesFromPattern p) = p := by
  funext j
  cases h : p j <;> simp [switchPattern, switchesFromPattern, h]

/-- The high-character action is a permutation of the first four coordinates
and multiplication by the signs encoded by the independent level changes. -/
theorem highCharacterAction (c : Equiv.Perm Column) (s : Column → Equiv.Perm Bool)
    (p : Pattern) (i : Fin 5) :
    highCharacter i (patternAction c s p) =
      highCharacter i (switchPattern s) * highCharacter (extendColumns c i) p := by
  change (∏ j ∈ highMask i, levelSign (s j (p (c j)))) =
    (∏ j ∈ highMask i, levelSign (s j false)) *
      (∏ j ∈ highMask (extendColumns c i), levelSign (p j))
  rw [Finset.prod_congr rfl (fun j _ => permutedLevelSign (s j) (p (c j))),
    Finset.prod_mul_distrib]
  rw [← mappedHighMask, Finset.prod_map]
  rfl

theorem highCharacterSquare :
    ∀ (i : Fin 5) (p : Pattern), highCharacter i p * highCharacter i p = 1 := by
  decide +kernel

theorem scaledSpectrumStored {n : ℕ} (h : BalancedHistogram n) (i : Fin 5) :
    spectrum h i = 4 * (spectralDataOf h).val i := by
  change spectrum h i = 4 * (spectrum h i / 4)
  have hb := spectrumModEight h i
  omega

theorem arraySpectrumForward {n : ℕ} (a b : OrthogonalArray n)
    (c : Equiv.Perm Column) (s : Column → Equiv.Perm Bool)
    (hm : ∀ p, rowMultiplicity b.val p = rowMultiplicity a.val ((patternAction c s).symm p))
    (i : Fin 5) :
    spectrum (histogram b) i =
      highCharacter i (switchPattern s) * spectrum (histogram a) (extendColumns c i) := by
  let action := patternAction c s
  change (∑ p, highCharacter i p * (rowMultiplicity b.val p : ℤ)) = _
  calc
    _ = ∑ p, highCharacter i (action p) * (rowMultiplicity a.val p : ℤ) := by
      apply Fintype.sum_equiv action.symm
      intro p
      simp [action, hm]
    _ = _ := by
      simp only [action, highCharacterAction, mul_assoc, ← Finset.mul_sum]
      rfl

theorem arraySpectrumReverse {n : ℕ} (a b : OrthogonalArray n)
    (c : Equiv.Perm Column) (s : Column → Equiv.Perm Bool)
    (hf : ∀ i, spectrum (histogram b) i =
      highCharacter i (switchPattern s) * spectrum (histogram a) (extendColumns c i)) :
    ∀ p, rowMultiplicity b.val p = rowMultiplicity a.val ((patternAction c s).symm p) := by
  let action := patternAction c s
  have h (p : Pattern) : rowMultiplicity b.val (action p) = rowMultiplicity a.val p := by
    have left := reconstructHistogram (histogram b) (action p)
    have right := reconstructHistogram (histogram a) p
    have terms (i : Fin 5) :
        highCharacter i (action p) * spectrum (histogram b) i =
        highCharacter (extendColumns c i) p * spectrum (histogram a) (extendColumns c i) := by
      simp only [action, highCharacterAction, hf]
      have sq := highCharacterSquare i (switchPattern s)
      calc
        _ = (highCharacter i (switchPattern s) * highCharacter i (switchPattern s)) *
            (highCharacter (extendColumns c i) p * spectrum (histogram a) (extendColumns c i)) := by
          ac_rfl
        _ = _ := by rw [sq, one_mul]
    simp only [terms] at left
    let term (i : Fin 5) := highCharacter i p * spectrum (histogram a) i
    have reorder : (∑ i, term (extendColumns c i)) = ∑ i, term i :=
      Fintype.sum_equiv (extendColumns c) (fun i => term (extendColumns c i)) term (fun _ => rfl)
    change 16 * ((histogram b).count (action p) : ℤ) =
      8 * (n : ℤ) + 4 + ∑ i, term (extendColumns c i) at left
    rw [reorder] at left
    have hh : 16 * ((histogram b).count (action p) : ℤ) =
        16 * ((histogram a).count p : ℤ) := left.trans right.symm
    have hcounts : ((histogram b).count (action p) : ℤ) =
        ((histogram a).count p : ℤ) := by omega
    exact_mod_cast hcounts
  intro p
  simpa [action] using h (action.symm p)

/-- The allowed row, column and level relabelings are exactly the indicated
sign-and-permutation action on the five scaled J-characteristics. -/
theorem arrayIso_iff_spectrum {n : ℕ} (a b : OrthogonalArray n) :
    ArrayIso a b ↔ ∃ (c : Equiv.Perm Column) (p : Pattern), ∀ i,
      (spectralDataOf (histogram b)).val i =
        highCharacter i p * (spectralDataOf (histogram a)).val (extendColumns c i) := by
  rw [arrayIso_iff_multiplicity]
  constructor
  · rintro ⟨c,s,hm⟩
    refine ⟨c, switchPattern s, fun i => ?_⟩
    have h := arraySpectrumForward a b c s hm i
    rw [scaledSpectrumStored (histogram b), scaledSpectrumStored (histogram a)] at h
    rw [mul_left_comm] at h
    omega
  · rintro ⟨c,p,h⟩
    refine ⟨c,switchesFromPattern p, arraySpectrumReverse a b c _ (fun i => ?_)⟩
    rw [switchPatternFrom, scaledSpectrumStored (histogram b), scaledSpectrumStored (histogram a),
      h i, mul_left_comm]

#print axioms arrayIso_iff_spectrum

end A130145
