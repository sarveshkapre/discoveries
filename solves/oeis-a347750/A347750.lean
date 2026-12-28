import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Intersections inside and outside a row of rectangles

A347750 and A159065. Use (height, horizontal coordinate) and number
the vertices on both horizontal lines from zero through n.
-/

open Set

namespace RowCrossings

abbrev Point := ℝ × ℝ
abbrev Idx (n : ℕ) := Fin (n + 1)

noncomputable def xAt {n : ℕ} (i j : Idx n) (t : ℝ) : ℝ :=
  (1 - t) * i.val + t * j.val

/-- Two distinct transversals through the same point. -/
def Double (n : ℕ) (p : Point) : Prop :=
  ∃ i j k l : Idx n, (i ≠ k ∨ j ≠ l) ∧
    xAt i j p.1 = p.2 ∧ xAt k l p.1 = p.2

/-- Intersections of distinct infinite lines, including either horizontal
line meeting a transversal. The two horizontal lines are parallel. -/
def allPoints (n : ℕ) : Set Point :=
  {p | Double n p ∨ ((p.1 = 0 ∨ p.1 = 1) ∧ ∃ i j : Idx n, xAt i j p.1 = p.2)}

/-- Interior crossings of the regular two - row drawing, counted once each. -/
def crossings (n : ℕ) : Set Point :=
  {p | Double n p ∧ 0 < p.1 ∧ p.1 < 1}

def outer (n : ℕ) : Set Point :=
  {p | Double n p ∧ (p.1 < 0 ∨ 1 < p.1)}

def middle (n : ℕ) := {p ∈ crossings n | 2 * p.1 = 1}
def rest (n : ℕ) := {p ∈ crossings n | 2 * p.1 ≠ 1}

def row (n : ℕ) (h : ℝ) := (fun i : Idx n => (h, (i.val : ℝ))) '' univ

variable {n : ℕ}

private lemma finite_double (n : ℕ) : {p | Double n p}.Finite := by
  let meet (w : Idx n × Idx n × Idx n × Idx n) : Point :=
    let i := w.1
    let j := w.2.1
    let k := w.2.2.1
    let l := w.2.2.2
    let t := ((k.val : ℝ) - i.val) /
      ((j.val : ℝ) - i.val - (l.val - (k.val : ℝ)))
    (t, xAt i j t)
  apply (finite_range meet).subset
  rintro ⟨t, x⟩ ⟨i, j, k, l, ne, a, b⟩
  simp only [xAt] at a b
  have eq : (k.val : ℝ) - i.val =
      t * ((j.val : ℝ) - i.val - (l.val - (k.val : ℝ))) := by linarith
  have nz : (j.val : ℝ) - i.val - (l.val - (k.val : ℝ)) ≠ 0 := by
    intro e
    rw [e, mul_zero] at eq
    have ik := (show k = i from Fin.ext (by exact_mod_cast sub_eq_zero.mp eq))
    subst k
    have jl : j = l := Fin.ext (by exact_mod_cast (show (j.val : ℝ) = l.val by linarith))
    exact ne.elim (fun h => h rfl) (fun h => h jl)
  refine ⟨(i, j, k, l), ?_⟩
  simp only [meet, (div_eq_iff nz).mpr eq]
  exact Prod.ext rfl a

private theorem decomp (n : ℕ) :
    allPoints n = (row n 0 ∪ row n 1) ∪ (crossings n ∪ outer n) := by
  ext ⟨t, x⟩
  by_cases hz : t = 0
  · subst t
    simp only [allPoints, row, crossings, outer, Double, mem_union, mem_image,
      mem_ofPred_eq, mem_univ, xAt, Prod.mk.injEq]
    simp
    grind
  by_cases ho : t = 1
  · subst t
    simp only [allPoints, row, crossings, outer, Double, mem_union, mem_image,
      mem_ofPred_eq, mem_univ, xAt, Prod.mk.injEq]
    simp
    grind
  simp only [allPoints, row, crossings, outer, mem_union, mem_image, mem_ofPred_eq,
    mem_univ, Prod.mk.injEq]
  have : (0 < t ∧ t < 1) ∨ t < 0 ∨ 1 < t := by grind
  grind

/-- Reverse the top vertices. -/
def rev (j : Idx n) : Idx n := ⟨n - j.val, by omega⟩

private lemma rev_injective : Function.Injective (rev (n := n)) := by
  intro i j e
  have := congrArg Fin.val e
  simp only [rev] at this
  exact Fin.ext (by omega)

/-- The projective symmetry in the affine chart away from its pole. -/
noncomputable def flip (n : ℕ) (p : Point) : Point :=
  (p.1 / (2 * p.1 - 1), (n * p.1 - p.2) / (2 * p.1 - 1))

private lemma flip_den (n : ℕ) (p : Point) (h : 2 * p.1 ≠ 1) :
    2 * (flip n p).1 - 1 = 1 / (2 * p.1 - 1) := by
  have := sub_ne_zero.mpr h
  simp only [flip]
  field_simp
  ring

private lemma flip_twice (n : ℕ) (p : Point) (h : 2 * p.1 ≠ 1) :
    flip n (flip n p) = p := by
  have := sub_ne_zero.mpr h
  rw [flip, flip_den n p h]
  simp only [flip]
  apply Prod.ext
  · change p.1 / (2 * p.1 - 1) / (1 / (2 * p.1 - 1)) = p.1
    rw [div_div_div_cancel_right₀ this, div_one]
  · change (n * (p.1 / (2 * p.1 - 1)) - (n * p.1 - p.2) / (2 * p.1 - 1)) / (1 / (2 * p.1 - 1)) = p.2
    rw [← mul_div_assoc, ← sub_div, div_div_div_cancel_right₀ this, div_one]
    ring

private lemma on_line {p : Point} (h : 2 * p.1 ≠ 1) (i j : Idx n)
    (e : xAt i j p.1 = p.2) :
    xAt i (rev j) (flip n p).1 = (flip n p).2 := by
  have := sub_ne_zero.mpr h
  simp only [flip, ← e, xAt, rev, Nat.cast_sub (show j.val ≤ n by omega)]
  rw [show 1 - p.1 / (2 * p.1 - 1) = (2 * p.1 - 1 - p.1) / (2 * p.1 - 1) by
    rw [sub_div, div_self this], div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  congr 1
  ring

private lemma map_double {p : Point} (h : 2 * p.1 ≠ 1) (d : Double n p) :
    Double n (flip n p) := by
  obtain ⟨i, j, k, l, ne, a, b⟩ := d
  exact ⟨i, rev j, k, rev l, ne.imp_right (fun f g => f (rev_injective g)),
    on_line h i j a, on_line h k l b⟩

private lemma outer_ne {p : Point} (h : p ∈ outer n) : 2 * p.1 ≠ 1 := by
  rcases h.2 with h | h <;> linarith

private lemma inside {p : Point} (h : p ∈ outer n) : flip n p ∈ rest n := by
  have nz := outer_ne h
  refine ⟨⟨map_double nz h.1, ?_⟩, ?_⟩
  · simp only [flip]
    rcases h.2 with h | h
    · have neg : 2 * p.1 - 1 < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg h neg, (div_lt_iff_of_neg neg).mpr (by linarith)⟩
    · have pos : 0 < 2 * p.1 - 1 := by linarith
      exact ⟨div_pos (by linarith) pos, (div_lt_iff₀ pos).mpr (by linarith)⟩
  · apply sub_ne_zero.mp
    rw [flip_den n p nz]
    exact one_div_ne_zero (sub_ne_zero.mpr nz)

private lemma outside {p : Point} (h : p ∈ rest n) : flip n p ∈ outer n := by
  obtain ⟨⟨d, lo, hi⟩, ne⟩ := h
  refine ⟨map_double ne d, ?_⟩
  simp only [flip]
  rcases ne.lt_or_gt with h | h
  · exact .inl (div_neg_of_pos_of_neg lo (by linarith))
  · exact .inr ((lt_div_iff₀ (by linarith : 0 < 2 * p.1 - 1)).mpr (by linarith))

theorem pairing (n : ℕ) : (outer n).ncard = (rest n).ncard := by
  refine ncard_congr (fun p _ => flip n p) (fun _ h => inside h) ?_ ?_
  · intro p q hp hq e
    simpa only [flip_twice n p (outer_ne hp), flip_twice n q (outer_ne hq)] using
      congrArg (flip n) e
  · exact fun p h => ⟨flip n p, outside h, flip_twice n p h.2⟩

private noncomputable def midpoint (s : ℕ) : Point := (1 / 2, s / 2)

private lemma mid_line (i j : Idx n) :
    xAt i j (1 / 2) = ((i.val : ℝ) + j.val) / 2 := by
  unfold xAt
  ring

/-- Only the two extreme sums have a unique representation. -/
private lemma middle_image (n : ℕ) :
    middle n = midpoint '' (↑(Finset.Ioo 0 (2 * n)) : Set ℕ) := by
  ext ⟨t, x⟩
  constructor
  · rintro ⟨⟨⟨i, j, k, l, ne, a, b⟩, _, _⟩, e⟩
    change 2 * t = 1 at e
    have ht : t = 1 / 2 := by linarith
    subst t
    change xAt i j (1 / 2) = x at a
    change xAt k l (1 / 2) = x at b
    rw [mid_line] at a b
    have eq : i.val + j.val = k.val + l.val := by
      exact_mod_cast (show (i.val : ℝ) + j.val = k.val + l.val by linarith)
    refine ⟨i.val + j.val, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Ioo]
      have diff : i.val ≠ k.val ∨ j.val ≠ l.val :=
        ne.imp (fun h e => h (Fin.ext e)) (fun h e => h (Fin.ext e))
      omega
    · simp only [midpoint, Nat.cast_add, a]
  · rintro ⟨s, hs, e⟩
    rw [← e]
    simp only [Finset.mem_coe, Finset.mem_Ioo] at hs
    let i : Idx n := ⟨min n s, by omega⟩
    let j : Idx n := ⟨s - i.val, by dsimp [i]; omega⟩
    let k : Idx n := ⟨i.val - 1, by omega⟩
    let l : Idx n := ⟨j.val + 1, by dsimp [j, i]; omega⟩
    have a : i.val + j.val = s := by dsimp [i, j]; omega
    have b : k.val + l.val = s := by dsimp [k, l, j, i]; omega
    have diff : i ≠ k := by
      apply Fin.ne_of_val_ne
      dsimp [k, i]
      omega
    refine ⟨⟨⟨i, j, k, l, .inl diff, ?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [midpoint, mid_line, ← Nat.cast_add, a]
    · simp only [midpoint, mid_line, ← Nat.cast_add, b]
    · norm_num [midpoint]
    · norm_num [midpoint]

theorem middle_count (n : ℕ) : (middle n).ncard = 2 * n - 1 := by
  have inj : Function.Injective midpoint := by
    intro a b h
    simpa [midpoint] using congrArg Prod.snd h
  rw [middle_image, ncard_image_of_injective _ inj, ncard_coe_finset, Nat.card_Ioo,
    Nat.sub_zero]

private lemma row_card (n : ℕ) (t : ℝ) : (row n t).ncard = n + 1 := by
  have inj : Function.Injective (fun i : Idx n => (t, (i.val : ℝ))) := by
    intro i j h
    exact Fin.ext (by simpa using congrArg Prod.snd h)
  rw [row, ncard_image_of_injective _ inj, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma inner_count (n : ℕ) :
    (crossings n).ncard = (2 * n - 1) + (rest n).ncard := by
  have eq : crossings n = middle n ∪ rest n := by
    ext p
    simp only [middle, rest, mem_union, mem_sep_iff]
    tauto
  have dis : Disjoint (middle n) (rest n) := disjoint_left.mpr fun _ a b => b.2 a.2
  have f : (crossings n).Finite := (finite_double n).subset (fun _ h => h.1)
  rw [eq, ncard_union_eq dis (f.sep _) (f.sep _), middle_count]

/-- Zabolotskii's relationship for every positive number of rectangles. -/
theorem formula (hn : 0 < n) :
    (allPoints n).ncard = 2 * (crossings n).ncard + 3 := by
  have fr (h : ℝ) : (row n h).Finite := finite_univ.image _
  have fi : (crossings n).Finite := (finite_double n).subset fun _ h => h.1
  have fo : (outer n).Finite := (finite_double n).subset fun _ h => h.1
  have rows : Disjoint (row n 0) (row n 1) := by
    apply disjoint_left.mpr
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, e⟩
    simp at e
  have sides : Disjoint (crossings n) (outer n) := by
    apply disjoint_left.mpr
    rintro p ⟨_, a, b⟩ ⟨_, c|c⟩ <;> linarith
  have dis : Disjoint (row n 0 ∪ row n 1) (crossings n ∪ outer n) := by
    apply disjoint_left.mpr
    simp only [mem_union, row, mem_image, mem_univ, true_and, crossings, outer, mem_ofPred_eq]
    rintro p (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> norm_num
  rw [decomp, ncard_union_eq dis ((fr 0).union (fr 1)) (fi.union fo),
    ncard_union_eq rows (fr 0) (fr 1), ncard_union_eq sides fi fo,
    row_card, row_card, pairing, inner_count]
  omega

end RowCrossings
