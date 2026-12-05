import Mathlib.Data.List.Rotate
import Mathlib.Tactic

namespace DuchonRotation

open Finset

def step (east : Bool) : ℤ := if east then 2 else -3

def height (w : List Bool) (i : ℕ) : ℤ :=
  ((w.take i).map step).sum

def balanced (w : List Bool) : Prop :=
  height w w.length = 0

def excursion (w : List Bool) : Prop :=
  balanced w ∧ ∀ i ≤ w.length, 0 ≤ height w i

def primitive (w : List Bool) : Prop :=
  0 < w.length ∧ balanced w ∧ ∀ i, 0 < i → i < w.length → 0 < height w i

@[simp] theorem height_zero (w : List Bool) : height w 0 = 0 := rfl

theorem height_append (u v : List Bool) (i : ℕ) :
    height (u++v) i = height u i + height v (i-u.length) := by
  simp [height, List.take_append]

theorem height_take (w : List Bool) {i j : ℕ} (hij : i ≤ j) :
    height (w.take j) i = height w i := by
  simp [height, List.take_take, min_eq_left hij]

theorem height_drop (w : List Bool) (i j : ℕ) :
    height (w.drop i) j = height w (i+j) - height w i := by
  have h := congrArg (fun l : List Bool => (l.map step).sum)
    (List.take_add (l := w) (i := i) (j := j))
  simp only [List.map_append, List.sum_append] at h
  change height w (i+j) = height w i + height (w.drop i) j at h
  omega

theorem height_bound (w : List Bool) {i : ℕ} (h : w.length ≤ i) :
    height w i = height w w.length := by
  simp [height, List.take_of_length_le h]

theorem height_rotate (w : List Bool) (hw : balanced w) {k i : ℕ}
    (hk : k ≤ w.length) (hi : i ≤ w.length) :
    height (w.rotate k) i =
      (if k+i ≤ w.length then height w (k+i) else height w (k+i-w.length)) -
        height w k := by
  rw [List.rotate_eq_drop_append_take hk, height_append, height_drop, List.length_drop]
  by_cases h : k+i ≤ w.length
  · rw [if_pos h, show i-(w.length-k) = 0 by omega, height_zero, add_zero]
  · rw [if_neg h, height_bound _ (by omega)]
    rw [show i-(w.length-k) = k+i-w.length by omega, height_take _ (by omega)]
    have hzero := hw
    unfold balanced at hzero
    omega

theorem balanced_rotate {w : List Bool} (hw : balanced w) {k : ℕ} (hk : k ≤ w.length) :
    balanced (w.rotate k) := by
  unfold balanced
  rw [List.length_rotate, height_rotate w hw hk le_rfl]
  by_cases h : k + w.length ≤ w.length
  · have h₀ : k=0 := by omega
    subst k
    simpa [balanced] using hw
  · rw [if_neg h, Nat.add_sub_cancel, sub_self]

theorem rotate_at_minimum {w : List Bool} (hw : balanced w) {k : ℕ}
    (hk : k ≤ w.length) (hm : ∀ i ≤ w.length, height w k ≤ height w i) :
    excursion (w.rotate k) := by
  refine ⟨balanced_rotate hw hk, ?_⟩
  intro i hi
  rw [List.length_rotate] at hi
  rw [height_rotate w hw hk hi]
  split <;> apply sub_nonneg.mpr <;> apply hm <;> omega

/-- The minimum immediately preceding the original starting point. -/
def cut (w : List Bool) (k : ℕ) : Prop :=
  k < w.length ∧ (∀ i ≤ w.length, height w k ≤ height w i) ∧
    (k=0 ∨ ∀ i, k < i → i ≤ w.length → height w k < height w i)

theorem cut_unique {w : List Bool} (hw : balanced w) {i j : ℕ}
    (hi : cut w i) (hj : cut w j) :
    i=j := by
  unfold balanced at hw
  obtain ⟨hiw,himin,his⟩ := hi
  obtain ⟨hjw,hjmin,hjs⟩ := hj
  have heq : height w i = height w j := le_antisymm (himin j hjw.le) (hjmin i hiw.le)
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases his with h₀ | hs
    · rcases hjs with h₁ | hst
      · omega
      · have h := hst w.length hjw le_rfl
        rw [hw] at h
        rw [h₀, height_zero] at heq
        omega
    · have h := hs j hij hjw.le
      omega
  · exact hij
  · rcases hjs with h₀ | hs
    · rcases his with h₁ | hst
      · omega
      · have h := hst w.length hiw le_rfl
        rw [hw] at h
        rw [h₀, height_zero] at heq
        omega
    · have h := hs i hij hiw.le
      omega

theorem cut_exists {w : List Bool} (hw : balanced w) (hlen : 0 < w.length) :
    ∃ k, cut w k := by
  unfold balanced at hw
  let values := (range w.length).image (height w)
  have hz : 0 ∈ values := by
    exact mem_image.mpr ⟨0, mem_range.mpr hlen, height_zero _⟩
  let mn := values.min' ⟨0,hz⟩
  have hmn : mn ∈ values := min'_mem _ _
  have hmn₀ : mn ≤ 0 := min'_le values 0 hz
  have hmin (i : ℕ) (hi : i ≤ w.length) : mn ≤ height w i := by
    rcases Nat.eq_or_lt_of_le hi with rfl | hi'
    · rwa [hw]
    · exact min'_le values _ (mem_image.mpr ⟨i, mem_range.mpr hi', rfl⟩)
  by_cases hm0 : mn=0
  · refine ⟨0,hlen,fun i hi => ?_,Or.inl rfl⟩
    simpa [hm0] using hmin i hi
  · let inds := (range w.length).filter fun i => height w i = mn
    have hnonempty : inds.Nonempty := by
      obtain ⟨i,hi,h⟩ := mem_image.mp hmn
      exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
    let k := inds.max' hnonempty
    have hk : k ∈ inds := max'_mem _ _
    have hkw : k < w.length := mem_range.mp (mem_filter.mp hk).1
    have hkm : height w k = mn := (mem_filter.mp hk).2
    refine ⟨k,hkw,fun i hi => hkm.symm ▸ hmin i hi,Or.inr ?_⟩
    intro i hki hi
    rw [hkm]
    rcases Nat.eq_or_lt_of_le hi with rfl | hi'
    · rw [hw]
      exact lt_of_le_of_ne hmn₀ hm0
    · apply lt_of_le_of_ne (hmin i hi)
      intro h
      exact (not_le_of_gt hki) (le_max' inds _ (mem_filter.mpr ⟨mem_range.mpr hi',h.symm⟩))

def mark (w : List Bool) (q : ℕ) : Prop :=
  q < w.length ∧ ∀ i, 0 < i → i ≤ q → 0 < height w i

def backward (n q : ℕ) : ℕ :=
  if q=0 then 0 else n-q

theorem backward_lt {n q : ℕ} (hq : q < n) : backward n q < n := by
  unfold backward
  split <;> omega

theorem backward_backward {n q : ℕ} (hq : q < n) :
    backward n (backward n q) = q := by
  by_cases h : q=0
  · simp [backward,h]
  · simp [backward,h,show n-q ≠ 0 by omega]
    omega

theorem rotate_backward {w : List Bool} {q : ℕ} (hq : q ≤ w.length) :
    (w.rotate q).rotate (backward w.length q) = w := by
  rw [List.rotate_rotate]
  by_cases h : q=0
  · simp [backward,h]
  · rw [backward, if_neg h, show q+(w.length-q)=w.length by omega, List.rotate_length]

theorem mark_of_cut {w : List Bool} (hw : balanced w) {k : ℕ}
    (hk : cut w k) : mark (w.rotate k) (backward w.length k) := by
  obtain ⟨hlen,_,htail⟩ := hk
  refine ⟨by simpa only [List.length_rotate] using backward_lt hlen, ?_⟩
  intro i hi hq
  rcases htail with h₀ | hstrict
  · simp [backward,h₀] at hq
    omega
  · have hk₀ : k ≠ 0 := by
      intro h
      have h' := hstrict w.length hlen le_rfl
      unfold balanced at hw
      rw [hw,h,height_zero] at h'
      omega
    rw [backward, if_neg hk₀] at hq
    rw [height_rotate w hw hlen.le (by omega), if_pos (by omega)]
    exact sub_pos.mpr (hstrict _ (by omega) (by omega))

theorem cut_of_mark {w : List Bool} {q : ℕ} (hw : excursion w) (hq : mark w q) :
    cut (w.rotate q) (backward w.length q) := by
  obtain ⟨hq,hs⟩ := hq
  obtain ⟨hb,hn⟩ := hw
  have hk : backward w.length q < (w.rotate q).length := by
    simpa only [List.length_rotate] using backward_lt hq
  refine ⟨hk, ?_, ?_⟩
  · intro i hi
    rw [List.length_rotate] at hi
    by_cases hq₀ : q=0
    · simpa [hq₀, backward] using hn i hi
    have hkpos : q+backward w.length q = w.length := by
      simp only [backward, if_neg hq₀]
      omega
    have hrot := height_rotate w hb hq.le (by simpa only [List.length_rotate] using hk.le)
    change height (w.rotate q) (backward w.length q) = _ at hrot
    rw [hkpos, if_pos le_rfl] at hrot
    have hb' : height w w.length = 0 := hb
    rw [hrot,hb',height_rotate w hb hq.le hi]
    split
    · have hh := hn (q+i) (by omega)
      omega
    · have hh := hn (q+i-w.length) (by omega)
      omega
  · by_cases hq₀ : q=0
    · left
      simp [backward,hq₀]
    · right
      intro i hki hi
      rw [List.length_rotate] at hi
      have hsum : q+backward w.length q = w.length := by
        simp only [backward, if_neg hq₀]
        omega
      have hrot := height_rotate w hb hq.le (by simpa only [List.length_rotate] using hk.le)
      change height (w.rotate q) (backward w.length q) = _ at hrot
      rw [hsum, if_pos le_rfl] at hrot
      have hb' : height w w.length = 0 := hb
      rw [hrot,hb',height_rotate w hb hq.le hi,if_neg (by omega)]
      have hp := hs (q+i-w.length) (by omega) (by omega)
      omega

abbrev Bridge (n : ℕ) := { w : List Bool // w.length=n ∧ balanced w }

abbrev Marked (n : ℕ) :=
  { u : List Bool × ℕ // u.1.length=n ∧ excursion u.1 ∧ mark u.1 u.2 }

private def forget_start (n : ℕ) (u : Marked n) : Bridge n :=
  ⟨u.1.1.rotate u.1.2, by rw [List.length_rotate]; exact u.2.1,
    balanced_rotate u.2.2.1.1 u.2.2.2.1.le⟩

/-- A bridge has a unique cyclic representation by an excursion with its
starting point marked before the first positive return. -/
noncomputable def bridge_marked_equiv {n : ℕ} (hn : 0 < n) : Marked n ≃ Bridge n :=
  Equiv.ofBijective (forget_start n) (by
    refine ⟨?_,?_⟩
    · intro u v h
      have hw := congrArg Subtype.val h
      change u.1.1.rotate u.1.2 = v.1.1.rotate v.1.2 at hw
      have hu := cut_of_mark u.2.2.1 u.2.2.2
      have hv := cut_of_mark v.2.2.1 v.2.2.2
      rw [← hw,v.2.1] at hv
      rw [u.2.1] at hu
      have hb := cut_unique (forget_start n u).2.2 hu hv
      have huq : u.1.2 < n := by simpa only [u.2.1] using u.2.2.2.1
      have hvq : v.1.2 < n := by simpa only [v.2.1] using v.2.2.2.1
      have hq := congrArg (backward n) hb
      rw [backward_backward huq,backward_backward hvq] at hq
      apply Subtype.ext
      apply Prod.ext _ hq
      have hr := congrArg (fun w : List Bool => w.rotate (backward n u.1.2)) hw
      change (u.1.1.rotate u.1.2).rotate (backward n u.1.2) =
        (v.1.1.rotate v.1.2).rotate (backward n u.1.2) at hr
      calc
        _ = (u.1.1.rotate u.1.2).rotate (backward n u.1.2) := by
          simpa only [u.2.1] using (rotate_backward u.2.2.2.1.le).symm
        _ = (v.1.1.rotate v.1.2).rotate (backward n u.1.2) := hr
        _ = _ := by
          rw [hq]
          simpa only [v.2.1] using rotate_backward v.2.2.2.1.le
    · intro w
      obtain ⟨k,hk⟩ := cut_exists w.2.2 (w.2.1.symm ▸ hn)
      refine ⟨⟨(w.1.rotate k,backward w.1.length k), ?_, ?_, mark_of_cut w.2.2 hk⟩,?_⟩
      · rw [List.length_rotate,w.2.1]
      · exact rotate_at_minimum w.2.2 hk.1.le hk.2.1
      · apply Subtype.ext
        exact rotate_backward hk.1.le)

#print axioms bridge_marked_equiv

end DuchonRotation
