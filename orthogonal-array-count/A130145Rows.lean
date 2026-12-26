module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145Rows.lean

public import A130145Arrays
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace A130145

open scoped BigOperators

abbrev Pattern := Column → Bool

/-- The histogram of a labelled array, before quotienting column operations. -/
def rowMultiplicity {n : ℕ} (a : BinaryArray n) (p : Pattern) : ℕ :=
  (Finset.univ.filter fun r => a r = p).card

/-- A count of all sixteen rows with the exact pairwise balance constraints. -/
structure BalancedHistogram (n : ℕ) where
  count : Pattern → ℕ
  total : ∑ p, count p = 8 * n + 4
  balance : ∀ c d : Column, c ≠ d → ∀ x y : Bool,
    ∑ p ∈ Finset.univ.filter (fun p : Pattern => p c = x ∧ p d = y), count p = 2*n+1

theorem rowMultiplicity_card {n} (a : BinaryArray n) (p : Pattern) :
    rowMultiplicity a p = Fintype.card {r : Runs n // a r = p} := by
  rw [Fintype.card_subtype]
  rfl

theorem restrictedCard {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    [DecidableEq β] (P : β → Prop) [DecidablePred P] :
    Fintype.card {r : α // P (f r)} =
      ∑ b ∈ Finset.univ.filter P, Fintype.card {r : α // f r = b} := by
  let g : {r : α // P (f r)} → {b : β // P b} := fun r => ⟨f r.val, r.property⟩
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv g).symm, Fintype.card_sigma]
  have eqFiber (b : {b : β // P b}) : {r : {r : α // P (f r)} // g r = b} ≃
      {r : α // f r = b.val} :=
    { toFun := fun r => ⟨r.val.val, congrArg Subtype.val r.property⟩
      invFun := fun r => ⟨⟨r.val, by rw [r.property]; exact b.property⟩, Subtype.ext r.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  conv_lhs =>
    arg 2
    intro b
    rw [Fintype.card_congr (eqFiber b)]
  exact (Finset.sum_subtype (Finset.univ.filter P) (fun b => by simp)
    (fun b => Fintype.card {r : α // f r = b})).symm

/-- Passing to the histogram retains every condition in the definition of an OA. -/
def histogram {n : ℕ} (a : OrthogonalArray n) : BalancedHistogram n where
  count := rowMultiplicity a.val
  total := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv a.val).symm
    simpa only [Fintype.card_sigma, Fintype.card_fin, rowMultiplicity_card] using h.symm
  balance := by
    intro c d h x y
    have hh := restrictedCard a.val (fun p : Pattern => p c = x ∧ p d = y)
    rw [Fintype.card_subtype, a.property c d h x y] at hh
    simpa only [rowMultiplicity_card] using hh.symm

noncomputable def rowsOf {n : ℕ} (h : BalancedHistogram n) :
    Runs n ≃ (Σ p : Pattern, Fin (h.count p)) := by
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_sigma, Fintype.card_fin, h.total]

noncomputable def arrayOfHistogram {n : ℕ} (h : BalancedHistogram n) : BinaryArray n :=
  fun r => (rowsOf h r).1

noncomputable def constructedFiber {n : ℕ} (h : BalancedHistogram n) (p : Pattern) :
    {r : Runs n // arrayOfHistogram h r = p} ≃ Fin (h.count p) :=
  (Equiv.subtypeEquivOfSubtype (p := fun q => q.1 = p) (rowsOf h)).trans
    { toFun := fun q => q.property ▸ q.val.2
      invFun := fun j => ⟨⟨p, j⟩, rfl⟩
      left_inv := by rintro ⟨⟨q,j⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }

theorem multiplicity_constructed {n : ℕ} (h : BalancedHistogram n) (p : Pattern) :
    rowMultiplicity (arrayOfHistogram h) p = h.count p := by
  rw [rowMultiplicity_card, Fintype.card_congr (constructedFiber h p), Fintype.card_fin]

/-- Every balanced histogram is represented by a binary array with the prescribed rows. -/
noncomputable def chooseArray {n : ℕ} (h : BalancedHistogram n) : OrthogonalArray n :=
  ⟨arrayOfHistogram h, by
    intro c d hc x y
    have hf := restrictedCard (arrayOfHistogram h) (fun p : Pattern => p c = x ∧ p d = y)
    rw [Fintype.card_subtype] at hf
    simpa only [← rowMultiplicity_card, multiplicity_constructed, h.balance c d hc x y] using hf⟩

@[simp] theorem histogram_chooseArray {n : ℕ} (h : BalancedHistogram n) :
    histogram (chooseArray h) = h := by
  have eqCount : (histogram (chooseArray h)).count = h.count :=
    funext (multiplicity_constructed h)
  generalize histogram (chooseArray h) = h' at eqCount ⊢
  cases h
  cases h'
  cases eqCount
  rfl

/-- Equality of row counts determines a row permutation covering every row. -/
theorem rowPermutation_of_multiplicity {n : ℕ} (a b : BinaryArray n)
    (h : ∀ p, rowMultiplicity a p = rowMultiplicity b p) :
    ∃ perm : Equiv.Perm (Runs n), ∀ r, a (perm r) = b r := by
  classical
  have cards (p : Pattern) : Fintype.card {r : Runs n // b r = p} =
      Fintype.card {r : Runs n // a r = p} := by
    simpa only [← rowMultiplicity_card] using (h p).symm
  let fiber (p : Pattern) := Fintype.equivOfCardEq (cards p)
  let perm := (Equiv.sigmaFiberEquiv b).symm.trans
    ((Equiv.sigmaCongrRight fiber).trans (Equiv.sigmaFiberEquiv a))
  exact ⟨perm, fun r => (fiber (b r) ⟨r, rfl⟩).property⟩

/-- The action of column permutations and independent level swaps on a row. -/
def patternAction (c : Equiv.Perm Column) (s : Column → Equiv.Perm Bool) : Equiv.Perm Pattern where
  toFun p j := s j (p (c j))
  invFun p j := (s (c.symm j)).symm (p (c.symm j))
  left_inv p := by funext j; simp
  right_inv p := by funext j; simp

theorem rowMultiplicity_equiv {n : ℕ} (a : BinaryArray n) (r : Equiv.Perm (Runs n))
    (t : Equiv.Perm Pattern) (p : Pattern) :
    rowMultiplicity (t ∘ a ∘ r) p = rowMultiplicity a (t.symm p) := by
  simp only [rowMultiplicity_card]
  apply Fintype.card_congr
  refine
    { toFun := fun x => ⟨r x.val, t.injective (x.property.trans (Equiv.apply_symm_apply _ _).symm)⟩
      invFun := fun x => ⟨r.symm x.val, by simp [Function.comp_apply, x.property]⟩
      left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply _ _)
      right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply _ _) }

/-- Array isomorphism is exactly the action of column operations on the histogram. -/
theorem arrayIso_iff_multiplicity {n : ℕ} (a b : OrthogonalArray n) :
    ArrayIso a b ↔ ∃ (c : Equiv.Perm Column) (s : Column → Equiv.Perm Bool),
      ∀ p, rowMultiplicity b.val p = rowMultiplicity a.val ((patternAction c s).symm p) := by
  constructor
  · rintro ⟨r,c,s,h⟩
    refine ⟨c,s,fun p => ?_⟩
    have hb : b.val = patternAction c s ∘ a.val ∘ r := by funext i j; exact h i j
    rw [hb, rowMultiplicity_equiv]
  · rintro ⟨c,s,h⟩
    let t := patternAction c s
    have hh (p : Pattern) : rowMultiplicity (t ∘ a.val) p = rowMultiplicity b.val p := by
      calc
        _ = rowMultiplicity a.val (t.symm p) := rowMultiplicity_equiv a.val (Equiv.refl _) t p
        _ = _ := (h p).symm
    obtain ⟨r,hr⟩ := rowPermutation_of_multiplicity _ _ hh
    exact ⟨r,c,s,fun i j => congrFun (hr i).symm j⟩

#print axioms histogram_chooseArray
#print axioms rowPermutation_of_multiplicity
#print axioms arrayIso_iff_multiplicity

end A130145
