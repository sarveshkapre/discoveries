import Bins
import Exchange
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-! Rounding counts in nested classes to their floor or ceiling. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p : Point J} {k : ℕ}

abbrev Pair := Color × Color
abbrev Aug (J : Type) := Option J ⊕ Pair
abbrev Bin := Color ⊕ Pair

def mapping (u : Rows J) : Bins.Map (Aug J) Bin where
  dst := Sum.elim
    (fun j z => j.elim (Sum.inl z) (fun a => Sum.inr (grp u a,u 1 a - z)))
    (fun x z => if z = 0 then Sum.inl x.2 else Sum.inr x)
  sign := Sum.elim Option.isSome (fun _ => true)

def entry (u : Rows J) (p : Point J) (t c : Color) := tab u p t (c-t)

def augPoint (u : Rows J) (p : Point J) : Point (Aug J) :=
  Sum.elim (extended p) (fun x z =>
    let f := Int.fract (entry u p x.1 x.2)
    if z = 0 then f else if z = 1 then 1-f else 0)

def old (x : Point (Aug J)) : Point J := fun j => x (.inl (some j))

def auxVal (x : Point (Aug J)) (t c : Color) : ℚ := x (.inr (t,c)) 0

lemma aug_valid (u : Rows J) (hp : Valid p) : Valid (augPoint u p) := by
  constructor
  · rintro ((_ | j) | ⟨t,c⟩) z
    · norm_num [augPoint,extended]
    · exact hp.nonneg j z
    · simp only [augPoint,Sum.elim_inr]
      split
      · exact Int.fract_nonneg _
      · split
        · exact sub_nonneg.mpr (Int.fract_lt_one _).le
        · exact le_rfl
  · rintro ((_ | j) | ⟨t,c⟩)
    · norm_num [augPoint,extended,Fin.sum_univ_three]
    · exact hp.mass j
    · simp only [augPoint,Sum.elim_inr,Fin.sum_univ_three]
      simp only [show (1 : Color) ≠ 0 by decide,show (2 : Color) ≠ 0 by decide,
        show (2 : Color) ≠ 1 by decide,if_false,if_true]
      ring

def binsum (u : Rows J) (x : Point (Aug J)) (b : Bin) :=
  stat (Bins.weight (mapping u) b) x

lemma at_parent (u : Rows J) (x : Point (Aug J)) (c : Color) :
    binsum u x (.inl c) = -(x (.inl none) c) + ∑ t, auxVal x t c := by
  simp [binsum,stat,Bins.weight,mapping,Fintype.sum_sum_type,Fintype.sum_option,
    Fintype.sum_prod_type,Bins.coeff,auxVal,ite_apply,ite_and,apply_ite]

lemma at_leaf (u : Rows J) {x : Point (Aug J)} (hx : Valid x) (t c : Color) :
    binsum u x (.inr (t,c)) = entry u (old x) t c + (1 - auxVal x t c) := by
  unfold binsum stat
  rw [Fintype.sum_sum_type,Fintype.sum_option]
  have h (j : J) :
      ∑ z, Bins.weight (mapping u) (.inr (t,c)) (.inl (some j)) z * x (.inl (some j)) z =
        if grp u j = t then old x j (pick u j (c-t)) else 0 := by
    by_cases g : grp u j = t
    · have e : ∀ z, u 1 j - z = c ↔ z = u 1 j - c := by
        intro z
        rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm,eq_comm]
      simp [Bins.weight,mapping,Bins.coeff,old,pick,g,e]
    · simp [Bins.weight,mapping,g]
  have h' (y : Pair) :
      ∑ z, Bins.weight (mapping u) (.inr (t,c)) (.inr y) z * x (.inr y) z =
        if y = (t,c) then 1 - auxVal x t c else 0 := by
    have hm := hx.mass (.inr y)
    rw [Fin.sum_univ_three] at hm ⊢
    simp only [Bins.weight,mapping,Bins.coeff,Sum.elim_inr,if_true,
      show (1 : Color) ≠ 0 by decide,show (2 : Color) ≠ 0 by decide,if_false,
      reduceCtorEq,Sum.inr.injEq]
    split
    · next e => subst y; unfold auxVal; linarith
    · ring
  simp [h,h',entry,tab,show ∀ z, Bins.weight (mapping u) (.inr (t,c)) (.inl none) z = 0
    from fun z => by simp [Bins.weight,mapping]]

lemma combine_bins (u : Rows J) {x : Point (Aug J)} (hx : Valid x) (c : Color) :
    binsum u x (.inl c) + ∑ t, binsum u x (.inr (t,c)) =
      massAt u (old x) 1 c - x (.inl none) c + 3 := by
  simp only [at_parent,at_leaf u hx,tab_first,entry,sum_add_distrib,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

lemma aux_init (u : Rows J) (p : Point J) (t c : Color) :
    auxVal (augPoint u p) t c = Int.fract (entry u p t c) := by
  simp [auxVal,augPoint]

lemma leaf_init (u : Rows J) (hp : Valid p) (t c : Color) :
    binsum u (augPoint u p) (.inr (t,c)) = (⌊entry u p t c⌋ : ℚ) + 1 := by
  rw [at_leaf u (aug_valid u hp),aux_init]
  change entry u p t c + _ = _
  linarith [Int.floor_add_fract (entry u p t c)]

lemma integral_bins (u : Rows J) (hp : Valid p) (he : ExactPair u p k)
    (b : Bin) : ∃ n : ℤ, binsum u (augPoint u p) b = n := by
  rcases b with c|⟨t,c⟩
  · refine ⟨(k : ℤ) + 3 - ∑ t, (⌊entry u p t c⌋ + 1),?_⟩
    have h := combine_bins u (aug_valid u hp) c
    simp only [leaf_init u hp] at h
    change _ = massAt u p 1 c - 1/3 + 3 at h
    rw [he.1,center] at h
    push_cast at *
    linarith
  · refine ⟨⌊entry u p t c⌋ + 1,?_⟩
    rw [leaf_init u hp]
    push_cast
    rfl

lemma fractional_thirds {x : ℚ} (h : ∃ n : ℤ, 3*x = n) :
    Int.fract x = 0 ∨ (1/3 ≤ Int.fract x ∧ Int.fract x ≤ 2/3) := by
  obtain ⟨n,hn⟩ := h
  let m := n - 3*⌊x⌋
  have e : 3 * Int.fract x = (m : ℚ) := by
    unfold m
    push_cast
    linarith [Int.floor_add_fract x]
  have h0 : (0 : ℤ) ≤ m := by
    have ht : (0 : ℚ) ≤ m := by linarith [Int.fract_nonneg x]
    exact_mod_cast ht
  have h1 : m < 3 := by
    have ht : (m : ℚ) < 3 := by linarith [Int.fract_lt_one x]
    exact_mod_cast ht
  by_cases hm : m = 0
  · left
    rw [hm,Int.cast_zero] at e
    linarith
  · have m1 : (1 : ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have m2 : (m : ℚ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
    right; constructor <;> linarith

lemma rounded_leaf (u : Rows J) (hp : Valid p) (hg : Grid u p)
    {x : Point (Aug J)} (hx : Valid x) (hr : Refines x (augPoint u p))
    (he : ∀ b, binsum u x b = binsum u (augPoint u p) b) (t c : Color) :
    |entry u (old x) t c - entry u p t c| ≤ 2/3 := by
  have h := he (.inr (t,c))
  rw [at_leaf u hx,at_leaf u (aug_valid u hp),aux_init] at h
  change _ = entry u p t c + _ at h
  rcases fractional_thirds (x := entry u p t c) (hg t (c-t)) with hz | ⟨l,v⟩
  · have h0 : auxVal x t c = 0 := hr (.inr (t,c)) 0 ((aux_init u p t c).trans hz)
    rw [abs_le]
    constructor <;> linarith
  · have h0 : 0 ≤ auxVal x t c := hx.nonneg _ _
    have h1 : auxVal x t c ≤ 1 := hx.le _ _
    rw [abs_le]
    constructor <;> linarith

def augCost (a : Point J) : Point (Aug J) := Sum.elim (extendCost a) (fun _ _ => 0)

lemma aug_cost (a : Point J) (x : Point (Aug J)) :
    stat (augCost a) x = stat a (old x) := by
  unfold augCost
  rw [split_stat,extra_cost]
  simp [stat,old]

#print axioms rounded_leaf
end
end Ternary
