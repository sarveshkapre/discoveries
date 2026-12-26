module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145Walsh.lean

public import A130145Rows
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace A130145

open scoped BigOperators

/-- A Walsh character indexed by a subset of the four columns. -/
def character (s : Finset Column) (p : Pattern) : ℤ :=
  ∏ c ∈ s, if p c then -1 else 1

/-- The integral transform of a row multiplicity function. -/
def walsh (m : Pattern → ℤ) (s : Finset Column) : ℤ :=
  ∑ p, character s p * m p

theorem rowOrthogonality :
    ∀ a b : Pattern, (∑ s : Finset Column, character s a * character s b) =
      if a = b then 16 else 0 := by
  decide +kernel

theorem columnOrthogonality :
    ∀ s t : Finset Column, (∑ p : Pattern, character s p * character t p) =
      if s = t then 16 else 0 := by
  decide +kernel

/-- Every integral row multiplicity is recovered from its sixteen coefficients. -/
theorem walshInverse (m : Pattern → ℤ) (p : Pattern) :
    ∑ s : Finset Column, character s p * walsh m s = 16 * m p := by
  calc
    _ = ∑ s : Finset Column, ∑ q : Pattern, (character s p * character s q) * m q := by
      simp only [walsh, Finset.mul_sum, mul_assoc]
    _ = ∑ q : Pattern, (∑ s : Finset Column, character s p * character s q) * m q := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp [rowOrthogonality, ite_mul]

/-- Conversely a prescribed set of coefficients determines the forward transform
of its inverse numerator. -/
theorem inverseWalsh (j : Finset Column → ℤ) (s : Finset Column) :
    walsh (fun p => ∑ t : Finset Column, character t p * j t) s = 16 * j s := by
  calc
    _ = ∑ p : Pattern, ∑ t : Finset Column, (character s p * character t p) * j t := by
      simp only [walsh, Finset.mul_sum, mul_assoc]
    _ = ∑ t : Finset Column, (∑ p : Pattern, character s p * character t p) * j t := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp [columnOrthogonality, ite_mul]

def cell (c d : Column) (x y : Bool) (p : Pattern) : ℤ :=
  if p c = x ∧ p d = y then 1 else 0

theorem walshCell {n : ℕ} (h : BalancedHistogram n)
    (c d : Column) (hc : c ≠ d) (x y : Bool) :
    ∑ p, cell c d x y p * (h.count p : ℤ) = (2 : ℤ) * n + 1 := by
  simp only [cell, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact_mod_cast h.balance c d hc x y

theorem smallMaskShape :
    ∀ s : Finset Column, 0 < s.card → s.card < 3 →
      ∃ c d : Column, c ≠ d ∧ (s = {c} ∨ s = {c, d}) := by
  decide +kernel

theorem singletonCells :
    ∀ (c d : Column) (p : Pattern), c ≠ d → character {c} p =
      cell c d false false p + cell c d false true p -
      cell c d true false p - cell c d true true p := by
  decide +kernel

theorem doubletonCells :
    ∀ (c d : Column) (p : Pattern), c ≠ d → character {c, d} p =
      cell c d false false p + cell c d true true p -
      cell c d true false p - cell c d false true p := by
  decide +kernel

theorem walshSmall {n : ℕ} (h : BalancedHistogram n) (s : Finset Column)
    (hs : 0 < s.card) (hs' : s.card < 3) : walsh (fun p => h.count p) s = 0 := by
  obtain ⟨c, d, hcd, rfl | rfl⟩ := smallMaskShape s hs hs'
  · simp only [walsh, singletonCells c d _ hcd, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, walshCell h c d hcd]
    ring
  · simp only [walsh, doubletonCells c d _ hcd, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, walshCell h c d hcd]
    ring

theorem walshEmpty {n : ℕ} (h : BalancedHistogram n) :
    walsh (fun p => h.count p) ∅ = (8 : ℤ) * n + 4 := by
  simp only [walsh, character, Finset.prod_empty, one_mul]
  exact_mod_cast h.total

/-- The first four J-characteristics omit one column each. The last uses all four. -/
def highMask (i : Fin 5) : Finset Column :=
  if h : i.val < 4 then Finset.univ.erase ⟨i.val, h⟩ else Finset.univ

def highCharacter (i : Fin 5) (p : Pattern) : ℤ := character (highMask i) p

theorem highMaskInjective : Function.Injective highMask := by decide +kernel

theorem highMasks :
    (Finset.univ.filter (fun s : Finset Column => 3 ≤ s.card)) =
      Finset.univ.map ⟨highMask, highMaskInjective⟩ := by
  decide +kernel

def spectrum {n : ℕ} (h : BalancedHistogram n) (i : Fin 5) : ℤ :=
  walsh (fun p => h.count p) (highMask i)

/-- The pair balances leave precisely the five nonconstant J-characteristics. -/
theorem reconstructHistogram {n : ℕ} (h : BalancedHistogram n) (p : Pattern) :
    16 * h.count p = 8 * (n : ℤ) + 4 + ∑ i, highCharacter i p * spectrum h i := by
  let m : Pattern → ℤ := fun p => h.count p
  let t : Finset Column → ℤ := fun s => character s p * walsh m s
  have eqTerm (s : Finset Column) :
      t s = (if s = ∅ then 8 * (n : ℤ) + 4 else 0) +
        (if 3 ≤ s.card then t s else 0) := by
    by_cases hs : s = ∅
    · subst s
      simp [t, m, character, walshEmpty h]
    · by_cases high : 3 ≤ s.card
      · simp [hs, high]
      · have nz : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
        simp [hs, high, t, m, walshSmall h s nz (by omega)]
  calc
    16 * h.count p = ∑ s, t s := (walshInverse m p).symm
    _ = ∑ s : Finset Column, ((if s = ∅ then 8 * (n : ℤ) + 4 else 0) +
        (if 3 ≤ s.card then t s else 0)) := Finset.sum_congr rfl (fun s _ => eqTerm s)
    _ = 8 * (n : ℤ) + 4 + ∑ s ∈ Finset.univ.filter (fun s : Finset Column => 3 ≤ s.card),
        t s := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, Finset.sum_filter]
    _ = _ := by rw [highMasks, Finset.sum_map]; rfl

/-- Recover the four row bits from the five J-characteristic signs. -/
def patternFromSigns (negative : Fin 5 → Bool) (c : Column) : Bool :=
  (negative c.castSucc != negative 4)

def evenSigns (negative : Fin 5 → Bool) : Prop :=
  (∑ i, if negative i then (1 : ℕ) else 0) % 2 = 0

theorem characterOfSigns :
    ∀ negative : Fin 5 → Bool, evenSigns negative → ∀ i : Fin 5,
      highCharacter i (patternFromSigns negative) = if negative i then -1 else 1 := by
  unfold evenSigns
  decide +kernel

theorem allPlus :
    ∀ i : Fin 5, highCharacter i (fun _ => false) = 1 := by
  decide +kernel

def pairPattern (i j : Fin 5) : Pattern :=
  patternFromSigns (fun k => decide (k = i ∨ k = j))

theorem characterPair :
    ∀ i j k : Fin 5, i ≠ j → highCharacter k (pairPattern i j) =
      1 - (if k = i then 2 else 0) - (if k = j then 2 else 0) := by
  decide +kernel

theorem thirdIndex : ∀ i j : Fin 5, ∃ k : Fin 5, i ≠ k ∧ j ≠ k := by
  decide +kernel

theorem baseSpectrum {n : ℕ} (h : BalancedHistogram n) :
    16 * h.count (fun _ => false) = 8 * (n : ℤ) + 4 + ∑ i, spectrum h i := by
  simpa only [allPlus, one_mul] using reconstructHistogram h (fun _ => false)

theorem pairSpectrum {n : ℕ} (h : BalancedHistogram n) (i j : Fin 5) (hij : i ≠ j) :
    16 * h.count (pairPattern i j) =
      8 * (n : ℤ) + 4 + (∑ k, spectrum h k) - 2 * (spectrum h i + spectrum h j) := by
  rw [reconstructHistogram]
  simp only [fun k => characterPair i j k hij, sub_mul, one_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- For an odd multiple of four rows every J-characteristic is 4 modulo 8. -/
theorem spectrumModEight {n : ℕ} (h : BalancedHistogram n) (i : Fin 5) :
    spectrum h i % 8 = 4 := by
  have base := baseSpectrum h
  have pair (j k : Fin 5) (hjk : j ≠ k) : (spectrum h j + spectrum h k) % 8 = 0 := by
    have hh := pairSpectrum h j k hjk
    omega
  have congruent (j k : Fin 5) : spectrum h j % 8 = spectrum h k % 8 := by
    obtain ⟨l, hjl, hkl⟩ := thirdIndex j k
    have hj := pair j l hjl
    have hk := pair k l hkl
    omega
  have h0 := congruent i 0
  have h1 := congruent i 1
  have h2 := congruent i 2
  have h3 := congruent i 3
  have h4 := congruent i 4
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at base
  change 16 * (h.count (fun _ => false) : ℤ) =
    8 * (n : ℤ) + 4 +
      (spectrum h 0 + (spectrum h 1 + (spectrum h 2 + (spectrum h 3 + spectrum h 4)))) at base
  omega

#print axioms walshInverse
#print axioms inverseWalsh
#print axioms reconstructHistogram
#print axioms spectrumModEight

end A130145
