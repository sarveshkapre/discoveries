import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The 27-dot problem, MathOverflow 508858

This file checks an explicit 30-visit path with real segment parameters,
the gap-to-cover bound and the reduction of a hypothetical 31 visits to
short disjoint runs. The finite geometry and the remaining enumeration
are separate, reproducible computations described in the README.
-/

open Finset

namespace GridVisits

structure Point where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

abbrev Grid := Fin 3 × Fin 3 × Fin 3

def point (i : Grid) : Point :=
  ⟨i.1.val, i.2.1.val, i.2.2.val⟩

/-- A shared grid vertex contributes once. Count the start separately,
then each half-open segment with the first endpoint excluded. -/
def Hits (a b p : Point) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    (p.x : ℝ) - a.x = t * ((b.x : ℝ) - a.x) ∧
    (p.y : ℝ) - a.y = t * ((b.y : ℝ) - a.y) ∧
    (p.z : ℝ) - a.z = t * ((b.z : ℝ) - a.z)

private def tick (j : Fin 6) := (j.val : ℤ) + 1

private def test (a b p : Point) : Prop :=
  ∃ j : Fin 6, 6 * (p.x - a.x) = tick j * (b.x - a.x) ∧
    6 * (p.y - a.y) = tick j * (b.y - a.y) ∧
    6 * (p.z - a.z) = tick j * (b.z - a.z)

private instance (a b p : Point) : Decidable (test a b p) := by unfold test; infer_instance

private lemma sixth {x y p : ℤ} {t : ℝ} (h : y - x ∣ 6)
    (e : (p : ℝ) - x = t * ((y : ℝ) - x)) : ∃ m : ℤ, (m : ℝ) = 6 * t := by
  obtain ⟨k, hk⟩ := h
  have eq : (6 : ℝ) = ((y : ℝ) - x) * k := by exact_mod_cast hk
  refine ⟨(p-x)*k, ?_⟩
  push_cast
  rw [e, eq]
  ring

def Aligned (a b : Point) : Prop :=
  b.x - a.x ∣ 6 ∨ b.y - a.y ∣ 6 ∨ b.z - a.z ∣ 6

instance (a b : Point) : Decidable (Aligned a b) := by unfold Aligned; infer_instance

private theorem test_iff {a b p : Point} (h : Aligned a b) : test a b p ↔ Hits a b p := by
  constructor
  · rintro ⟨j, hx, hy, hz⟩
    have ht : (1 : ℤ) ≤ tick j ∧ tick j ≤ 6 := by unfold tick; omega
    have ha : (1 : ℝ) ≤ tick j := by exact_mod_cast ht.1
    have hb : (tick j : ℝ) ≤ 6 := by exact_mod_cast ht.2
    refine ⟨tick j / 6, by linarith, by linarith, ?_, ?_, ?_⟩
    · have e : 6*((p.x : ℝ)-a.x) = tick j * ((b.x : ℝ)-a.x) := by exact_mod_cast hx
      linarith
    · have e : 6*((p.y : ℝ)-a.y) = tick j * ((b.y : ℝ)-a.y) := by exact_mod_cast hy
      linarith
    · have e : 6*((p.z : ℝ)-a.z) = tick j * ((b.z : ℝ)-a.z) := by exact_mod_cast hz
      linarith
  · rintro ⟨t, ht, ht', hx, hy, hz⟩
    have ex : ∃ m : ℤ, (m : ℝ) = 6*t := by
      rcases h with h | h | h
      · exact sixth h hx
      · exact sixth h hy
      · exact sixth h hz
    obtain ⟨m,e⟩ := ex
    have lo : 0 < m := by exact_mod_cast (show 0 < (m : ℝ) by linarith)
    have hi : m ≤ 6 := by exact_mod_cast (show (m : ℝ) ≤ 6 by linarith)
    let j : Fin 6 := ⟨(m-1).toNat, by omega⟩
    have eq : tick j = m := by unfold tick j; simp; omega
    refine ⟨j, ?_, ?_, ?_⟩ <;> rw [eq]
    · exact_mod_cast (show 6*((p.x : ℝ)-a.x) = m * ((b.x : ℝ)-a.x) by rw [e,hx]; ring)
    · exact_mod_cast (show 6*((p.y : ℝ)-a.y) = m * ((b.y : ℝ)-a.y) by rw [e,hy]; ring)
    · exact_mod_cast (show 6*((p.z : ℝ)-a.z) = m * ((b.z : ℝ)-a.z) by rw [e,hz]; ring)

def path : List Point :=
  [⟨2,2,2⟩, ⟨2,2,-1⟩, ⟨-1,-1,2⟩, ⟨2,2,2⟩, ⟨0,0,0⟩,
   ⟨0,3,0⟩, ⟨0,0,3⟩, ⟨3,0,0⟩, ⟨0,0,0⟩, ⟨0,3,3⟩,
   ⟨3,0,0⟩, ⟨0,3,0⟩, ⟨3,0,3⟩, ⟨0,0,0⟩]

def start (i : Fin 13) := path[i.val]'(by change i.val < 14; omega)
def finish (i : Fin 13) := path[i.val+1]'(by change i.val+1 < 14; omega)

private def computed (g : Grid) :=
  (if point g = path[0] then 1 else 0) +
  (Finset.univ.filter fun i => test (start i) (finish i) (point g)).card

noncomputable def visits (g : Grid) : ℕ := by
  classical
  exact (if point g = path[0] then 1 else 0) +
    (Finset.univ.filter fun i => Hits (start i) (finish i) (point g)).card

theorem configuration : ∀ i, Aligned (start i) (finish i) := by decide +kernel

private lemma counts (g : Grid) : visits g = computed g := by
  classical
  unfold visits computed
  congr 2
  ext i
  simp only [Finset.mem_filter, test_iff (configuration i)]

set_option maxHeartbeats 2000000 in
theorem witness : (∀ g : Grid, 0 < visits g) ∧ ∑ g : Grid, visits g = 30 := by
  simp_rw [counts]
  decide +kernel

/-! ## Run bounds

The computer check about disjoint bridges is used only through the
hypothesis `Bridges`. A run is a list of two- and three-point hit sets.
-/

abbrev Arc := Finset Grid
abbrev Run := List Arc

def cover : Run → Arc
  | [] => ∅
  | a :: r => a ∪ cover r

def Twos (r : Run) := ∀ a ∈ r, a.card = 2
def Thick (r : Run) := ∀ a ∈ r, a.card = 2 ∨ a.card = 3

/-- No two triples joined by a string of pairwise disjoint two-hit arcs
can have all the hits in that interval distinct. -/
def Bridges (r : Run) : Prop :=
  ∀ (before : Run) (a : Arc) (mid : Run) (b : Arc) (after : Run),
    r = before ++ a :: (mid ++ b :: after) →
    a.card = 3 → Twos mid → b.card = 3 →
    (cover (a :: (mid ++ [b]))).card ≤ 2 * mid.length + 5

private lemma cover_append (r s : Run) : cover (r ++ s) = cover r ∪ cover s := by
  induction r with
  | nil => simp [cover]
  | cons a r ih => simp [cover, ih, union_assoc]

private lemma bound_two {r : Run} (h : Twos r) : (cover r).card ≤ 2*r.length := by
  induction r with
  | nil => simp [cover]
  | cons a r ih =>
    have b := h a (by simp)
    specialize ih (fun c hc => h c (by simp [hc]))
    rw [cover, List.length_cons]
    exact (card_union_le _ _).trans (by omega)

private lemma split_run {r : Run} (h : Thick r) :
    Twos r ∨ ∃ (mid : Run) (b : Arc) (after : Run),
      r = mid ++ b :: after ∧ Twos mid ∧ b.card = 3 := by
  induction r with
  | nil => left; simp [Twos]
  | cons a r ih =>
    rcases h a (by simp) with ha | ha
    · specialize ih (fun c hc => h c (by simp [hc]))
      rcases ih with ht | ⟨m,b,s,rfl,hm,hb⟩
      · left
        exact fun c hc => (List.mem_cons.mp hc).elim (fun e => e ▸ ha) (ht c)
      · exact .inr ⟨a::m,b,s,rfl,fun c hc =>
          (List.mem_cons.mp hc).elim (fun e => e ▸ ha) (hm c),hb⟩
    exact .inr ⟨[],a,r,rfl,by simp [Twos],ha⟩

private lemma Bridges.tail {r s : Run} (g : Bridges (r ++ s)) : Bridges s := by
  rintro before a mid b after rfl
  exact g (r ++ before) a mid b after (by simp)

/-- A run of length L covers at most 2L+1 distinct points. -/
theorem run_bound (r : Run) (h : Thick r) (g : Bridges r) :
    (cover r).card ≤ 2*r.length + 1 := by
  induction r using (measure List.length).wf.induction with
  | h r ih =>
    cases r with
    | nil => simp [cover]
    | cons a r =>
      have ok : Thick r := fun c hc => h c (by simp [hc])
      rcases h a (by simp) with ha | ha
      · have t := ih r (by change r.length < (a :: r).length; simp) ok (Bridges.tail (r := [a]) g)
        rw [cover, List.length_cons]
        exact (card_union_le _ _).trans (by omega)
      rcases split_run ok with short | ⟨mid,b,s,rfl,hm,hb⟩
      · have t := bound_two short
        rw [cover, List.length_cons]
        exact (card_union_le _ _).trans (by omega)
      have t := ih (b :: s) (by
        change (b :: s).length < (a :: (mid ++ b :: s)).length
        simp; omega)
        (fun c hc => ok c (List.mem_append_right _ hc))
        (Bridges.tail (r := a::mid) g)
      have gap := g [] a mid b s rfl ha hm hb
      let p := cover (a :: (mid ++ [b]))
      let q := cover (b :: s)
      have sub : b ⊆ p ∩ q := by
        simp only [p, q, cover, cover_append, union_empty]
        exact fun i hi => mem_inter.mpr
          ⟨mem_union_right _ (mem_union_right _ hi), mem_union_left _ hi⟩
      have eq : cover (a :: (mid ++ b :: s)) = p ∪ q := by
        ext i
        simp only [p, q, cover, cover_append, mem_union, notMem_empty]
        tauto
      have u := card_union_add_card_inter p q
      have l := card_le_card sub
      change p.card ≤ _ at gap
      change q.card ≤ _ at t
      rw [eq]
      simp only [List.length_cons, List.length_append] at t ⊢
      omega

def unionRuns : List Run → Arc
  | [] => ∅
  | r :: rs => cover r ∪ unionRuns rs

def lengthSum (rs : List Run) := (rs.map List.length).sum

private lemma run_list (rs : List Run) (h : ∀ r ∈ rs, Thick r ∧ Bridges r) :
    (unionRuns rs).card ≤ 2*lengthSum rs + rs.length := by
  induction rs with
  | nil => simp [unionRuns, lengthSum]
  | cons r rs ih =>
    obtain ⟨a,b⟩ := h r (by simp)
    have t := run_bound r a b
    specialize ih fun s hs => h s (by simp [hs])
    have e : lengthSum (r::rs) = r.length + lengthSum rs := by simp [lengthSum]
    rw [unionRuns, e, List.length_cons]
    exact (card_union_le _ _).trans (by omega)

/-- A list of tight runs whose masks are mutually disjoint. -/
def Packed (rs : List Run) :=
  (∀ r ∈ rs, (cover r).card = 2*r.length + 1) ∧
    rs.Pairwise (fun r s => Disjoint (cover r) (cover s))

private lemma sub_union {r : Run} {rs : List Run} (hr : r ∈ rs) :
    cover r ⊆ unionRuns rs := by
  induction rs with
  | nil => simp at hr
  | cons s rs ih =>
    rw [unionRuns]
    rcases List.mem_cons.mp hr with rfl | h
    · exact subset_union_left
    exact (ih h).trans subset_union_right

private lemma equality (rs : List Run) (h : ∀ r ∈ rs, Thick r ∧ Bridges r)
    (tight : (unionRuns rs).card = 2*lengthSum rs + rs.length) : Packed rs := by
  induction rs with
  | nil => simp [Packed]
  | cons r rs ih =>
    obtain ⟨a,b⟩ := h r (by simp)
    have t := run_bound r a b
    have tail : ∀ s ∈ rs, Thick s ∧ Bridges s := fun s hs => h s (by simp [hs])
    have u := run_list rs tail
    have e : lengthSum (r::rs) = r.length + lengthSum rs := by simp [lengthSum]
    rw [unionRuns, e, List.length_cons] at tight
    have l := card_union_add_card_inter (cover r) (unionRuns rs)
    have dis : Disjoint (cover r) (unionRuns rs) := by
      apply disjoint_iff_inter_eq_empty.mpr
      exact card_eq_zero.mp (by omega)
    obtain ⟨bound, pair⟩ := ih tail (by omega)
    constructor
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · omega
      exact bound s hs
    · exact List.pairwise_cons.mpr
        ⟨fun s hs => disjoint_of_subset_right (sub_union hs) dis, pair⟩

/-- Even allowing one new point per thin segment, a cover of 27 by 13
segments forces all runs to be tight and exhausts every separation. -/
theorem tight_cover (rs : List Run) (cuts : ℕ)
    (total : lengthSum rs + cuts = 13) (pieces : rs.length ≤ cuts+1)
    (h : ∀ r ∈ rs, Thick r ∧ Bridges r)
    (covers : 27 ≤ (unionRuns rs).card + cuts) :
    rs.length = cuts+1 ∧ Packed rs := by
  have bound := run_list rs h
  exact ⟨by omega, equality rs h (by omega)⟩

/-- Starting a run with a two costs one. Each switch of type is free
unless it occurs on the grid, and equal types cost at least one. -/
def price (two nextTwo joint : Bool) : ℕ :=
  (if two = nextTwo then 1 else 0) +
    (if joint && (two || nextTwo) then 2 else 0)

theorem price_step (two nextTwo joint : Bool)
    (h : two = false → nextTwo = false → joint = true) :
    (price two nextTwo joint : ℤ) + (if nextTwo then 1 else 0) =
    (if two then 1 else 0) + 1 - 2*((if nextTwo then 0 else 1) - (if joint then 1 else 0)) := by
  revert h
  cases two <;> cases nextTwo <;> cases joint <;> decide

/-- For a proposed 31 visits, the sum of run costs is at most 4-2c.
Here gain is visits beyond the 27 distinct points. -/
theorem budget (cuts length runs : ℕ) (gain cost : ℤ)
    (total : length + cuts = 13) (pieces : runs = cuts+1)
    (account : cost = length - (runs : ℤ) - 2*gain)
    (nonneg : 0 ≤ cost) (attempt : 4 ≤ gain) :
    cuts ≤ 2 ∧ cost ≤ 4 - 2*(cuts : ℤ) := by omega

end GridVisits
