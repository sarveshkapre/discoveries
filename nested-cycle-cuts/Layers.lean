module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
A finite nested version of the recursive cutoff of Flin, Raevskaya, Stimpert,
Suomela and Yang (arXiv:2603.04235). Two tie directions permit exact integer
counting. Only the input prefix [0,q) matters in a q-letter rule.
-/
namespace NestedCut
open Finset

abbrev Rule := ℕ → ℕ → ℕ → Bool

def bit (b : Bool) : ℤ := if b then 1 else 0

def outgoing (f : Rule) (q x y : ℕ) : ℤ :=
  ∑ z ∈ range q, bit (f x y z)

def incoming (f : Rule) (q x y : ℕ) : ℤ :=
  ∑ w ∈ range q, bit (f w x y)

def pair (q : ℕ) (a b : ℤ) : ℤ := q * (a+b) - 2*a*b

def weight (f : Rule) (q x y : ℕ) : ℤ :=
  pair q (outgoing f q x y) (incoming f q x y)

def cuts (f : Rule) (q : ℕ) : ℤ :=
  ∑ x ∈ range q, ∑ y ∈ range q, weight f q x y

def literal (f : Rule) (q : ℕ) : ℤ :=
  ∑ x ∈ range q, ∑ y ∈ range q, ∑ w ∈ range q, ∑ z ∈ range q,
    if f w x y ≠ f x y z then (1 : ℤ) else 0

theorem count_formula (f : Rule) (q : ℕ) : literal f q = cuts f q := by
  have hm (a b : Bool) :
      (if a ≠ b then (1:ℤ) else 0) = bit a + bit b - 2 * bit b * bit a := by
    cases a <;> cases b <;> decide
  unfold literal cuts weight pair incoming outgoing
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [hm, sum_sub_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← sum_mul, ← mul_sum]
  ring

/-- Letter groups have lengths l, m, l. The inner rule is used exactly
on the cube where all three letters belong to the middle group. -/
def layer (l m : ℕ) (f : Rule) : Rule := fun x y z =>
  if l+m ≤ y then decide (x < l+m ∨ z < l+m)
  else if l+m ≤ x ∨ l+m ≤ z then false
  else if y < l then decide (x ≤ y ∨ z < y)
  else if x < l ∨ z < l then true
  else f (x-l) (y-l) (z-l)

lemma bit_true : bit true = 1 := rfl
lemma bit_false : bit false = 0 := rfl

lemma cutoff (q a : ℕ) (ha : a ≤ q) :
    (∑ i ∈ range q, if i < a then (1:ℤ) else 0) = a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [sum_range_add]
  have h : (∑ i ∈ range a, if i < a then (1:ℤ) else 0) =
      ∑ _i ∈ range a, (1:ℤ) := by
    refine sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  rw [h]
  simp

lemma cut_one {q a : ℕ} (ha : a ≤ q) (g : ℕ → Bool)
    (h : ∀ i < q, g i = true ↔ i < a) :
    (∑ i ∈ range q, bit (g i)) = a := by
  rw [← cutoff q a ha]
  refine sum_congr rfl fun i hi => ?_
  simp only [bit, h i (mem_range.mp hi)]

lemma cut_none {q : ℕ} (g : ℕ → Bool) (h : ∀ i < q, g i = false) :
    (∑ i ∈ range q, bit (g i)) = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [h i (mem_range.mp hi), bit_false]

lemma cut_middle (l m : ℕ) (g G : ℕ → Bool)
    (a : ∀ i < l, g i = true) (b : ∀ i < m, g (l+i) = G i)
    (c : ∀ i < l, g (l+m+i) = false) :
    (∑ i ∈ range (l+m+l), bit (g i)) = l + ∑ i ∈ range m, bit (G i) := by
  rw [sum_range_add, sum_range_add]
  have ha := cut_one (le_refl l) g (fun i hi => iff_of_true (a i hi) hi)
  have hc := cut_none (q := l) (fun i => g (l+m+i)) c
  rw [ha, hc, add_zero]
  congr 1
  exact sum_congr rfl fun i hi => congrArg bit (b i (mem_range.mp hi))

variable (f : Rule) (l m : ℕ) {x y : ℕ}

lemma whigh (hx : l+m ≤ x) (hy : l+m ≤ y) :
    weight (layer l m f) (l+m+l) x y = pair (l+m+l) (l+(m:ℕ) : ℕ) (l+(m:ℕ) : ℕ) := by
  unfold weight outgoing incoming
  congr 1
  · apply cut_one (by omega)
    intro i _
    simp [layer, hy, Nat.not_lt.mpr hx]
  · apply cut_one (by omega)
    intro i _
    simp [layer, hx, Nat.not_lt.mpr hy]

lemma wleft (hx : x < l+m) (hy : l+m ≤ y) :
    weight (layer l m f) (l+m+l) x y = (↑(l+m+l) : ℤ)^2 := by
  have a : outgoing (layer l m f) (l+m+l) x y = ↑(l+m+l : ℕ) := by
    apply cut_one (le_refl _)
    intro i hi
    simp [layer,hy,hx,hi]
  have b : incoming (layer l m f) (l+m+l) x y = 0 := by
    apply cut_none
    intro i _
    simp [layer,not_le.mpr hx,hy]
  unfold weight
  rw [a,b]
  unfold pair
  push_cast
  ring

lemma wright (hx : l+m ≤ x) (hy : y < l+m) :
    weight (layer l m f) (l+m+l) x y = (↑(l+m+l) : ℤ)^2 := by
  have a : outgoing (layer l m f) (l+m+l) x y = 0 := by
    apply cut_none
    intro i _
    simp [layer,not_le.mpr hy,hx]
  have b : incoming (layer l m f) (l+m+l) x y = ↑(l+m+l : ℕ) := by
    apply cut_one (le_refl _)
    intro i hi
    simp [layer,hx,hy,hi]
  unfold weight
  rw [a,b]
  unfold pair
  push_cast
  ring

lemma wlowUp (hx : x < l) (hxy : x ≤ y) (hy : y < l+m) :
    weight (layer l m f) (l+m+l) x y =
      pair (l+m+l) (↑(l+m : ℕ)) (↑(x+1 : ℕ)) := by
  unfold weight outgoing incoming
  congr 1
  · apply cut_one (by omega)
    intro i _
    simp only [layer, if_neg (show ¬l+m ≤ y by omega)]
    split_ifs <;> simp_all; omega
  · apply cut_one (by omega)
    intro i _
    simp only [layer, if_neg (show ¬l+m ≤ x by omega)]
    split_ifs <;> simp_all <;> omega

lemma wlowDown (hy : y < l) (hxy : y < x) (hx : x < l+m) :
    weight (layer l m f) (l+m+l) x y =
      pair (l+m+l) (↑y) (↑(l+m : ℕ)) := by
  unfold weight outgoing incoming
  congr 1
  · apply cut_one (by omega)
    intro i _
    simp only [layer, if_neg (show ¬l+m ≤ y by omega)]
    split_ifs <;> simp_all; omega
  · apply cut_one (by omega)
    intro i _
    simp only [layer, if_neg (show ¬l+m ≤ x by omega)]
    split_ifs <;> simp_all; omega

lemma wmid (hx : x < m) (hy : y < m) :
    weight (layer l m f) (l+m+l) (l+x) (l+y) =
      2 * (l:ℤ) * (l+m : ℕ) + weight f m x y := by
  have a : outgoing (layer l m f) (l+m+l) (l+x) (l+y) = l + outgoing f m x y := by
    refine cut_middle l m _ (f x y) ?_ ?_ ?_
    · intro i hi
      simp [layer, not_le.mpr hx, not_le.mpr hy, hi, show ¬l+m ≤ i by omega]
    · intro i hi
      simp [layer, not_le.mpr hx, not_le.mpr hy, not_le.mpr hi]
    · intro i hi
      simp [layer, not_le.mpr hy]
  have b : incoming (layer l m f) (l+m+l) (l+x) (l+y) = l + incoming f m x y := by
    refine cut_middle l m _ (fun i => f i x y) ?_ ?_ ?_
    · intro i hi
      simp [layer, not_le.mpr hx, not_le.mpr hy, hi, show ¬l+m ≤ i by omega]
    · intro i hi
      simp [layer, not_le.mpr hx, not_le.mpr hy, not_le.mpr hi]
    · intro i hi
      simp [layer, not_le.mpr hx]
  unfold weight
  rw [a,b]
  unfold pair
  push_cast
  ring
end NestedCut
