module

public import SquareBand
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Counting full tiling lists

A full tiling must cover exactly the cells of the square. Delete the
unit tiles to obtain the smaller objects counted in the row theorems.
Conversely, every missing unit cell has a unique possible unit tile.
The equivalence here is on size lists, not on placements.
-/

namespace SquareLists.Grid
open Finset
abbrev Cell := ℕ × ℕ

def board (n : ℕ) : Finset Cell := range n ×ˢ range n
def cells (t : Tile) : Finset Cell :=
  Ico t.x (t.x+t.side) ×ˢ Ico t.y (t.y+t.side)

def covered : List Tile → Finset Cell
  | [] => ∅
  | t::ts => cells t ∪ covered ts

@[simp] lemma board_mem {v : Cell} {n : ℕ} :
    v ∈ board n ↔ v.1 < n ∧ v.2 < n := by simp [board]

@[simp] lemma cells_mem {v : Cell} {t : Tile} :
    v ∈ cells t ↔ (t.x ≤ v.1 ∧ v.1 < t.x+t.side) ∧ (t.y ≤ v.2 ∧ v.2 < t.y+t.side) := by
  simp [cells]

lemma covered_mem {v : Cell} {ts : List Tile} :
    v ∈ covered ts ↔ ∃ t ∈ ts, v ∈ cells t := by
  induction ts with
  | nil => simp [covered]
  | cons t ts ih => simp [covered,ih]

lemma covered_subset {n : ℕ} {ts : List Tile} (h : ∀ t ∈ ts, inside n n t) :
    covered ts ⊆ board n := by
  intro v hv
  obtain ⟨t,ht,hm⟩ := covered_mem.mp hv
  obtain ⟨hx,hy⟩ := h t ht
  rw [cells_mem] at hm
  exact board_mem.mpr ⟨hm.1.2.trans_le hx, hm.2.2.trans_le hy⟩

lemma footprint (t : Tile) : #(cells t) = t.side^2 := by
  simp [cells,Nat.card_Ico,sq]

lemma area {ts : List Tile} (h : ts.Pairwise separate) :
    deficit (ts.map Tile.side) + (ts.length:ℤ) = #(covered ts) := by
  induction ts with
  | nil => simp [deficit,covered]
  | cons t ts ih =>
    rw [List.pairwise_cons] at h
    have hd : Disjoint (cells t) (covered ts) := by
      apply Finset.disjoint_left.mpr
      intro v hv hm
      obtain ⟨s,hs,hu⟩ := covered_mem.mp hm
      have he := h.1 s hs
      rw [cells_mem] at hv hu
      unfold separate at he
      omega
    rw [covered,card_union_of_disjoint hd,footprint,List.map_cons,deficit,
      List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    linarith only [ih h.2]

def unit (v : Cell) : Tile := ⟨1,v.1,v.2⟩

lemma unit_mem {v w : Cell} : v ∈ cells (unit w) ↔ v = w := by
  rw [cells_mem,Prod.ext_iff]
  simp only [unit]
  omega

lemma units_separate {r : Finset Cell} : (r.toList.map unit).Pairwise separate := by
  rw [List.pairwise_map]
  have h : r.toList.Pairwise (· ≠ ·) := r.nodup_toList
  apply h.imp
  intro v w hne
  rw [Ne,Prod.ext_iff] at hne
  simp only [separate,unit]
  omega

lemma append_units {n : ℕ} {ts : List Tile} (h : ∀ t ∈ ts, inside n n t)
    (hp : ts.Pairwise separate) :
    let r := board n \ covered ts
    let us := ts ++ (r.toList.map unit)
    (∀ t ∈ us, inside n n t) ∧ us.Pairwise separate ∧ covered us = board n := by
  let r := board n \ covered ts
  have comp (p : Cell) (hp : p ∈ r.toList) : p ∈ board n ∧ p ∉ covered ts :=
    mem_sdiff.mp (mem_toList.mp hp)
  refine ⟨?_,List.pairwise_append.mpr ⟨hp,units_separate,?_⟩,?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with hs|hs
    · exact h _ hs
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
    exact board_mem.mp (comp v hv).1
  · intro t ht s hs
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
    have hn : v ∉ cells t := fun he => (comp v hv).2 (covered_mem.mpr ⟨t,ht,he⟩)
    rw [cells_mem] at hn
    simp only [separate,unit]
    omega
  · ext v
    rw [covered_mem]
    constructor
    · rintro ⟨t,ht,hc⟩
      rcases List.mem_append.mp ht with hs|hs
      · exact covered_subset h (covered_mem.mpr ⟨t,hs,hc⟩)
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
      rw [unit_mem.mp hc]
      exact (comp w hw).1
    · intro hv
      by_cases he : v ∈ covered ts
      · obtain ⟨t,ht,hh⟩ := covered_mem.mp he
        exact ⟨t,List.mem_append_left _ ht,hh⟩
      have hm : v ∈ r.toList := mem_toList.mpr (mem_sdiff.mpr ⟨hv,he⟩)
      exact ⟨unit v,List.mem_append_right _ (List.mem_map_of_mem hm),unit_mem.mpr rfl⟩

/-- Size lists of actual tilings. Coverage is a hypothesis, not inferred
from the tile count. Sorting avoids counting permutations. -/
def full (n k : ℕ) : Set (List ℕ) :=
  {xs | xs.Pairwise (· ≥ ·) ∧ (∀ t ∈ xs, 1 ≤ t) ∧ xs.length = k ∧
    ∃ ts : List Tile, ts.map Tile.side = xs ∧ (∀ t ∈ ts, inside n n t) ∧
      ts.Pairwise separate ∧ covered ts = board n}

def strip (xs : List ℕ) := xs.filter fun t => decide (2 ≤ t)

lemma strip_deficit {xs : List ℕ} (h : ∀ t ∈ xs, 1 ≤ t) :
    deficit (strip xs) = deficit xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    rw [List.forall_mem_cons] at h
    change deficit (List.filter _ _) = _
    rw [List.filter_cons]
    by_cases ht : 2 ≤ t
    · rw [ite_eq_left (decide_eq_true ht),deficit,deficit]
      exact congrArg (_ + ·) (ih h.2)
    · have he : t = 1 := by omega
      subst t
      simpa [strip,deficit] using ih h.2

lemma recover {xs : List ℕ} (hs : xs.Pairwise (· ≥ ·)) (h : ∀ t ∈ xs, 1 ≤ t) :
    xs = strip xs ++ List.replicate (xs.length-(strip xs).length) 1 := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    rw [List.pairwise_cons] at hs
    rw [List.forall_mem_cons] at h
    by_cases ht : 2 ≤ t
    · have ht' : strip (t::xs) = t::strip xs := by simp [strip,ht]
      rw [ht',List.length_cons,List.length_cons,Nat.succ_sub_succ_eq_sub,List.cons_append]
      exact congrArg (t :: ·) (ih hs.2 h.2)
    · have hall : ∀ b ∈ t::xs, b = 1 := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hm
        · omega
        · have := h.2 _ hm
          have : b ≤ t := hs.1 _ hm
          omega
      have he : strip (t::xs) = [] := List.filter_eq_nil_iff.mpr (fun b hb => by simp [hall b hb])
      rw [he,List.length_nil,Nat.sub_zero,List.nil_append]
      exact List.eq_replicate_length.mpr hall

lemma balance {n : ℕ} {ts : List Tile} (hp : ts.Pairwise separate) (hc : covered ts = board n) :
    deficit (ts.map Tile.side) + ((ts.map Tile.side).length:ℤ) = (n:ℤ)^2 := by
  rw [List.length_map,area hp,hc,board,card_product,card_range,sq,Nat.cast_mul]

lemma delete_units {n k : ℕ} {xs : List ℕ} (hx : xs ∈ full n k) :
    strip xs ∈ lists n k := by
  obtain ⟨hs,hu,hk,ts,rfl,hin,hp,hc⟩ := hx
  refine ⟨hs.filter _,fun x hm => of_decide_eq_true (List.mem_filter.mp hm).2,?_,?_⟩
  · rw [strip_deficit hu,← hk]
    exact balance hp hc
  · rw [strip,List.filter_map]
    exact ⟨_,rfl,fun t ht => hin t (List.mem_filter.mp ht).1,hp.filter _⟩

lemma restore_units {n k : ℕ} {xs : List ℕ} (hx : xs ∈ lists n k) :
    ∃ ys ∈ full n k, strip ys = xs := by
  obtain ⟨hs,hu,hk,ts,he,hin,hp⟩ := hx
  let r := board n \ covered ts
  let us := ts ++ r.toList.map unit
  obtain ⟨hi,ht,hc⟩ := append_units hin hp
  have hm : us.map Tile.side = xs ++ List.replicate r.toList.length 1 := by
    rw [show us = ts ++ r.toList.map unit from rfl,List.map_append,he]
    congr 1
    apply List.eq_replicate_iff.mpr
    constructor
    · simp
    intro b hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
    rfl
  have hs' : (us.map Tile.side).Pairwise (· ≥ ·) := by
    rw [hm,List.pairwise_append]
    refine ⟨hs,List.pairwise_replicate.mpr (.inr le_rfl),?_⟩
    intro b hb v hv
    have := (List.mem_replicate.mp hv).2
    have := hu b hb
    omega
  have hu' : ∀ t ∈ us.map Tile.side, 1 ≤ t := by
    rw [hm]
    intro t h
    rcases List.mem_append.mp h with h|h
    · exact le_trans (by decide : 1 ≤ 2) (hu t h)
    · exact (List.mem_replicate.mp h).2.ge
  have hr : strip (us.map Tile.side) = xs := by
    rw [hm,strip,List.filter_append,List.filter_eq_self.mpr (fun b hb => decide_eq_true (hu b hb)),
      List.filter_eq_nil_iff.mpr (fun b hb => by simp [(List.mem_replicate.mp hb).2]),List.append_nil]
  refine ⟨us.map Tile.side,⟨hs',hu',?_,us,rfl,hi,ht,hc⟩,hr⟩
  have hB := balance (ts:=us) ht hc
  rw [← strip_deficit hu',hr] at hB
  omega

/-- Counting nonunit lists gives exactly the number of distinct full lists
of length k admitting a tiling of the n-by-n board. -/
theorem count_full (n k : ℕ) : (full n k).ncard = T n k := by
  have he : strip '' (full n k) = lists n k := by
    ext xs
    constructor
    · rintro ⟨ys,hy,rfl⟩
      exact delete_units hy
    · exact restore_units
  have hi : Set.InjOn strip (full n k) := by
    intro xs hx ys hy he
    have h₁ := recover hx.1 hx.2.1
    have h₂ := recover hy.1 hy.2.1
    rw [hx.2.2.1,he] at h₁
    rw [hy.2.2.1] at h₂
    exact h₁.trans h₂.symm
  rw [T,← he,hi.ncard_image]

end SquareLists.Grid
