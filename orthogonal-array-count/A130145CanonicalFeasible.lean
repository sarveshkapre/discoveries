module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145CanonicalFeasible.lean

public import A130145Normal
public import A130145Spectrum
public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace A130145

open scoped BigOperators

def SignedTuple.coeffs (t : SignedTuple) (i : Fin 5) : ℤ :=
  #[t.a, t.b, t.c, t.d, t.e][i.val]!

theorem sumTupleCoeffs (t : SignedTuple) :
    ∑ i, t.coeffs i = t.a + t.b + t.c + t.d + t.e := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change t.a + (t.b + (t.c + (t.d + t.e))) = _
  ring

theorem oddTupleCoeffs {t : SignedTuple} {n : ℕ} (h : t.valid n) (i : Fin 5) :
    t.coeffs i % 2 = 1 := by
  rcases h with ⟨ha,hb,hc,hd,he,_⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

/-- The all-positive row sign vector minimizes the row numerator in the signed
normal form. A positive coefficient is allowed only at a smallest magnitude. -/
def MonotoneSigns (u : Fin 5 → ℤ) : Prop :=
  (∀ i, u i ≤ 0) ∨ ∃ least, 0 ≤ u least ∧ ∀ i ≠ least, u i ≤ -u least

theorem normalMinimum {t : SignedTuple} {n : ℕ} (h : t.valid n) : MonotoneSigns t.coeffs := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,hab,hbc,hor⟩
  rcases hor with ⟨hcd,hde⟩ | ⟨hcd,hed⟩
  · by_cases he : 0 ≤ t.e
    · refine Or.inr ⟨4, he, fun i hi => ?_⟩
      fin_cases i <;> simp [SignedTuple.coeffs] at hi ⊢ <;> omega
    · refine Or.inl (fun i => ?_)
      fin_cases i <;> simp [SignedTuple.coeffs] <;> omega
  · by_cases hd : 0 ≤ t.d
    · refine Or.inr ⟨3, hd, fun i hi => ?_⟩
      fin_cases i <;> simp [SignedTuple.coeffs] at hi ⊢ <;> omega
    · refine Or.inl (fun i => ?_)
      fin_cases i <;> simp [SignedTuple.coeffs] <;> omega

def negativeMask (p : Pattern) : Finset (Fin 5) :=
  Finset.univ.filter fun i => highCharacter i p = -1

theorem evenMask :
    ∀ p : Pattern, ((negativeMask p).card : ℤ) % 2 = 0 := by
  decide +kernel

theorem maskPartners :
    ∀ (p : Pattern) (i : Fin 5), i ∈ negativeMask p →
      ∃ j : Fin 5, j ≠ i ∧ j ∈ negativeMask p := by
  decide +kernel

theorem maskCharacter :
    ∀ (p : Pattern) (i : Fin 5), highCharacter i p = if i ∈ negativeMask p then -1 else 1 := by
  decide +kernel

theorem rowNumeratorDifference (n : ℕ) (u : Fin 5 → ℤ) (p : Pattern) :
    rowNumerator n u p =
      2 * (n : ℤ) + 1 + (∑ i, u i) - 2 * (∑ i ∈ negativeMask p, u i) := by
  have eqTerm (i : Fin 5) :
      highCharacter i p * u i = u i - (if i ∈ negativeMask p then 2 * u i else 0) := by
    rw [maskCharacter]
    split_ifs <;> ring
  rw [rowNumerator]
  simp only [eqTerm, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.mul_sum]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

theorem negativeSumEven (u : Fin 5 → ℤ) (hu : ∀ i, u i % 2 = 1) (p : Pattern) :
    (∑ i ∈ negativeMask p, u i) % 2 = 0 := by
  have eqs (i : Fin 5) (_ : i ∈ negativeMask p) : u i ≡ (1 : ℤ) [ZMOD 2] := hu i
  have hh := Int.ModEq.sum eqs
  change (∑ i ∈ negativeMask p, u i) % 2 = (∑ _i ∈ negativeMask p, (1 : ℤ)) % 2 at hh
  simpa [evenMask, nsmul_eq_mul] using hh

theorem negativeSumNonpos (u : Fin 5 → ℤ) (hu : MonotoneSigns u) (p : Pattern) :
    (∑ i ∈ negativeMask p, u i) ≤ 0 := by
  let neg := negativeMask p
  rcases hu with hn | ⟨least,hl,hrest⟩
  · exact Finset.sum_nonpos (fun i _ => hn i)
  · by_cases hm : least ∈ neg
    · obtain ⟨j, hj, hjm⟩ := maskPartners p least hm
      have hj' : j ∈ neg.erase least := Finset.mem_erase.mpr ⟨hj, hjm⟩
      have first := Finset.sum_erase_add neg u hm
      have second := Finset.sum_erase_add (neg.erase least) u hj'
      have rest : (∑ i ∈ (neg.erase least).erase j, u i) ≤ 0 := by
        apply Finset.sum_nonpos
        intro i hi
        have hne : i ≠ least := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hb := hrest i hne
        omega
      have hjBound := hrest j hj
      change (∑ i ∈ neg, u i) ≤ 0
      omega
    · apply Finset.sum_nonpos
      intro i hi
      have hne : i ≠ least := fun h => hm (h ▸ hi)
      have hb := hrest i hne
      omega

/-- Every literal signed normal form gives nonnegative integer row counts for
all sixteen rows of an actual orthogonal array. -/
def spectralDataOfNormal {n : ℕ} (t : SignedTuple) (h : t.valid n) : SpectralData (n+1) :=
  ⟨t.coeffs, by
    intro p
    have baseline : 2 * ((n+1 : ℕ) : ℤ) + 1 + (∑ i, t.coeffs i) = 4 * (t.k : ℤ) := by
      have hh := h.2.2.2.2.2.2.2.2.2.2.1
      rw [sumTupleCoeffs]
      omega
    have even := negativeSumEven t.coeffs (oddTupleCoeffs h) p
    have nonpos := negativeSumNonpos t.coeffs (normalMinimum h) p
    rw [rowNumeratorDifference, baseline]
    omega⟩

/-- Realization in the source array type, with the original coefficient values. -/
theorem normalRealized {n : ℕ} (t : SignedTuple) (h : t.valid n) :
    ∃ a : OrthogonalArray (n+1), (spectralDataOf (histogram a)).val = t.coeffs := by
  let data := spectralDataOfNormal t h
  refine ⟨chooseArray (histogramOfSpectrum data), ?_⟩
  rw [histogram_chooseArray]
  exact congrArg Subtype.val ((spectralEquiv (n+1)).right_inv data)

#print axioms normalRealized

end A130145
