module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145Classification.lean

public import A130145CanonicalForm

@[expose] public section

namespace A130145

open scoped BigOperators

theorem ordered_normal_magnitudes {n : ℕ} {t : SignedTuple} (h : t.valid n) :
    Antitone (firstMagnitudes t.coeffs) := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,hab,hbc,hor⟩
  intro i j hij
  rcases hor with ⟨hcd,hde⟩ | ⟨hcd,hed⟩ <;>
    fin_cases i <;> fin_cases j <;>
    simp [firstMagnitudes, SignedTuple.coeffs, Fin.le_def] at hij ⊢ <;> omega

theorem all_normal_magnitudes {n : ℕ} {t : SignedTuple} (h : t.valid n) :
    ∀ i, signatureMagnitude (signature t.coeffs) i = (t.coeffs i).natAbs := by
  have hm : (signature t.coeffs).first = firstMagnitudes t.coeffs :=
    sortedMagnitudes_fixed _ (ordered_normal_magnitudes h)
  apply Fin.lastCases
  · rfl
  · intro j
    rw [signatureMagnitude_first, hm]
    rfl

theorem normal_signs (t : SignedTuple) :
    (signature t.coeffs).sign = polarity t.a * polarity t.b * polarity t.c *
      polarity t.d * polarity t.e := by
  change signProduct t.coeffs = _
  simp only [signProduct, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change polarity t.a * (polarity t.b * (polarity t.c * (polarity t.d * polarity t.e))) = _
  ring

theorem normal_fixed {n : ℕ} {t : SignedTuple} (h : t.valid n) :
    canonicalCoefficients (signature t.coeffs) = t.coeffs := by
  have hm := all_normal_magnitudes h
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,hab,hbc,hor⟩
  have h3 : (signature t.coeffs).first 3 = t.d.natAbs := by
    have h := hm ((3 : Column).castSucc)
    rw [signatureMagnitude_first] at h
    exact h
  have hh : (signature t.coeffs).last = t.e.natAbs := rfl
  have hp (i : Fin 5) : polarity (t.coeffs i) =
      if (signature t.coeffs).sign = 1 ∧ i = signPosition (signature t.coeffs)
      then 1 else -1 := by
    rcases hor with ⟨hcd,hde⟩ | ⟨hcd,hed⟩
    · have hda : t.e.natAbs ≤ t.d.natAbs := by omega
      have na : ¬0 < t.a := by omega
      have nb : ¬0 < t.b := by omega
      have nc : ¬0 < t.c := by omega
      have nd : ¬0 < t.d := by omega
      by_cases he : 0 < t.e <;> fin_cases i <;>
        simp [signPosition, h3, hh, hda, normal_signs, polarity, he, na, nb, nc, nd,
          SignedTuple.coeffs] <;> decide
    · have hda : ¬t.e.natAbs ≤ t.d.natAbs := by omega
      have na : ¬0 < t.a := by omega
      have nb : ¬0 < t.b := by omega
      have nc : ¬0 < t.c := by omega
      have ne : ¬0 < t.e := by omega
      by_cases hd : 0 < t.d <;> fin_cases i <;>
        simp [signPosition, h3, hh, hda, normal_signs, polarity, hd, na, nb, nc, ne,
          SignedTuple.coeffs] <;> decide
  funext i
  have hi := polarityRecover (t.coeffs i)
  rw [hp] at hi
  rw [canonicalCoefficients, hm]
  split_ifs at hi ⊢ <;> simpa using hi

theorem normal_unique {n : ℕ} {t u : SignedTuple} (ht : t.valid n) (hu : u.valid n)
    (h : signature t.coeffs = signature u.coeffs) : t = u := by
  have hc : t.coeffs = u.coeffs := by
    rw [← normal_fixed ht, ← normal_fixed hu, h]
  have ea : t.a = u.a := congrFun hc 0
  have eb : t.b = u.b := congrFun hc 1
  have ec : t.c = u.c := congrFun hc 2
  have ed : t.d = u.d := congrFun hc 3
  have ee : t.e = u.e := congrFun hc 4
  have ht_eq := ht.2.2.2.2.2.2.2.2.2.2.1
  have hu_eq := hu.2.2.2.2.2.2.2.2.2.2.1
  have ek : t.k = u.k := by omega
  cases t
  cases u
  simp_all

noncomputable def chooseNormalArray {n : ℕ} (t : {t : SignedTuple // t.valid n}) :
    OrthogonalArray (n+1) :=
  Classical.choose (normalRealized t.val t.property)

theorem chooseNormalArray_spec {n : ℕ} (t : {t : SignedTuple // t.valid n}) :
    (spectralDataOf (histogram (chooseNormalArray t))).val = t.val.coeffs :=
  Classical.choose_spec (normalRealized t.val t.property)

noncomputable def normalClass {n : ℕ} (t : {t : SignedTuple // t.valid n}) :
    ArrayClass (n+1) := Quotient.mk _ (chooseNormalArray t)

/-- The signed tuples classify actual binary arrays modulo row permutations,
column permutations, and independent level swaps in the columns. -/
noncomputable def stufkenTangClassification (n : ℕ) :
    ArrayClass (n+1) ≃ {t : SignedTuple // t.valid n} := by
  refine (Equiv.ofBijective (@normalClass n) ⟨?_, ?_⟩).symm
  · intro t u h
    have hi := (arrayIso_iff_signature _ _).mp (Quotient.exact h)
    rw [chooseNormalArray_spec, chooseNormalArray_spec] at hi
    exact Subtype.ext (normal_unique t.property u.property hi)
  · intro a
    induction a using Quotient.inductionOn with
    | _ a =>
      let u := spectralDataOf (histogram a)
      let odd := scaledSpectrumOdd (histogram a)
      refine ⟨canonicalTuple u odd, Quotient.sound ((arrayIso_iff_signature _ _).mpr ?_)⟩
      rw [chooseNormalArray_spec]
      exact canonicalTuple_signature u odd

/-- For each positive N = n + 1, the isomorphism-class count for
OA(8N+4,4,2,2) is the sum of the colored partition counts from 0 to N-1. -/
theorem arrays_count (n : ℕ) :
    Nat.card (ArrayClass (n+1)) =
      ∑ j : Fin (n+1), Nat.card {p : ColoredParts // p.weight = j.val} :=
  arrays_count_from_stufken_tang n (stufkenTangClassification n)

#print axioms stufkenTangClassification
#print axioms arrays_count

end A130145
