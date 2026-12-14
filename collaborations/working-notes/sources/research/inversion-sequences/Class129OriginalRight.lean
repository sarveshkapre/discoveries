module

public import Class110Cardinality
public import Class129Patterns
public import Class129Recurrence

@[expose] public section

namespace Class129

open Class110
open scoped BigOperators

structure OriginalRightState where
  position : ℕ
  maximum : ℕ
  cutoff : ℕ

namespace OriginalRightState

def gap (s : OriginalRightState) : ℕ := s.maximum - s.cutoff

def high (s : OriginalRightState) : ℕ := s.position - s.maximum - 1

def next (s : OriginalRightState) (x : ℕ) : OriginalRightState :=
  if x < s.maximum then ⟨s.position + 1, s.maximum, x + 1⟩
  else if x = s.maximum then ⟨s.position + 1, s.maximum, s.cutoff⟩
  else ⟨s.position + 1, x, s.maximum⟩

def values (s : OriginalRightState) : List ℕ :=
  ((List.range s.gap).map fun a => s.maximum - 1 - a) ++
    s.maximum :: (List.range (s.position - s.maximum)).map (fun k => s.position - k)

def branches (s : OriginalRightState) : List (ℕ × OriginalRightState) :=
  s.values.map fun x => (x, s.next x)

theorem mem_values (s : OriginalRightState) (x : ℕ)
    (cutoff_le : s.cutoff ≤ s.maximum) (maximum_lt : s.maximum < s.position) :
    x ∈ s.values ↔ s.cutoff ≤ x ∧ x ≤ s.position := by
  unfold values
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨a, ha, rfl⟩ | rfl | ⟨k, hk, rfl⟩)
    · unfold gap at ha
      omega
    · omega
    · omega
  · rintro ⟨hxlo, hxhi⟩
    rcases Nat.lt_trichotomy x s.maximum with h | h | h
    · exact .inl ⟨s.maximum - 1 - x, by unfold gap; omega, by omega⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨s.position - x, by omega, by omega⟩)

theorem values_nodup (s : OriginalRightState) : s.values.Nodup := by
  unfold values
  rw [List.nodup_append, List.nodup_cons]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · refine List.Nodup.map_on (fun a ha b hb he => ?_) List.nodup_range
    have h₁ := List.mem_range.mp ha
    have h₂ := List.mem_range.mp hb
    unfold gap at h₁ h₂
    omega
  · simp only [List.mem_map, List.mem_range, not_exists]
    intro k
    omega
  · refine List.Nodup.map_on (fun a ha b hb he => ?_) List.nodup_range
    have h₁ := List.mem_range.mp ha
    have h₂ := List.mem_range.mp hb
    omega
  · simp only [List.mem_map, List.mem_range, List.mem_cons]
    unfold gap
    rintro a ⟨i, hi, rfl⟩ b (rfl | ⟨j, hj, rfl⟩) <;> omega

structure Realizes (e : ℕ → ℕ) (n : ℕ) (s : OriginalRightState) : Prop where
  good : GoodPrefix originalRightBad e n
  position_eq : s.position = n
  present : Seen e n s.maximum
  greatest : ∀ a, Seen e n a → a ≤ s.maximum
  cutoff_le : s.cutoff ≤ s.maximum
  legal : ∀ y, OriginalRightAdmissible e n y ↔ s.cutoff ≤ y

theorem Realizes.maximum_lt {e n s} (h : Realizes e n s) : s.maximum < s.position := by
  obtain ⟨i, hi, hiVal⟩ := h.present
  have := h.good.2 i hi
  have he := h.position_eq
  omega

private theorem admissible_point_right (e : ℕ → ℕ) (n x y : ℕ) :
    OriginalRightAdmissible (point e n x) n y ↔ OriginalRightAdmissible e n y := by
  constructor <;> intro h i j hij hj
  · simpa only [point_lt e x hj, point_lt e x (Nat.lt_trans hij hj)] using h i j hij hj
  · simpa only [point_lt e x hj, point_lt e x (Nat.lt_trans hij hj)] using h i j hij hj

theorem Realizes.good_step {e n s} (h : Realizes e n s) (x : ℕ) :
    GoodPrefix originalRightBad (point e n x) (n + 1) ↔
      s.cutoff ≤ x ∧ x ≤ s.position := by
  constructor
  · intro hg
    have hx := hg.2 n (by omega)
    have hadm := ((originalRight_succ_iff _ _).mp hg.1).2
    rw [point_same, admissible_point_right, h.legal] at hadm
    exact ⟨hadm, by simpa [h.position_eq] using hx⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨(originalRight_succ_iff _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · exact (avoids_congr _ e (point e n x) n fun i hi => (point_lt e x hi).symm).mp h.good.1
    · rw [point_same, admissible_point_right, h.legal]
      exact hlo
    · intro i hi
      by_cases last : i = n
      · subst i
        simpa [h.position_eq] using hhi
      · have earlier : i < n := by omega
        rw [point_lt e x earlier]
        exact h.good.2 i earlier

theorem Realizes.advance {e n s} (h : Realizes e n s) (x : ℕ)
    (hx : x ∈ s.values) : Realizes (point e n x) (n + 1) (s.next x) := by
  have bounds := (mem_values s x h.cutoff_le h.maximum_lt).mp hx
  have good := (h.good_step x).mpr bounds
  have present := (seen_point e n x _).mpr h.present
  have seen_next (a : ℕ) : Seen (point e n x) (n + 1) a ↔ Seen e n a ∨ a = x := by
    rw [seen_succ_iff, seen_point, point_same]
  have legal (y : ℕ) :
      OriginalRightAdmissible (point e n x) (n + 1) y ↔
        s.cutoff ≤ y ∧ (x < s.maximum → x < y) ∧ (s.maximum < x → s.maximum ≤ y) := by
    rw [originalRight_admissible_succ _ _ s.maximum _ present, admissible_point_right, h.legal,
      point_same]
    intro a ha
    exact h.greatest a ((seen_point e n x a).mp ha)
  rcases Nat.lt_trichotomy x s.maximum with lt | eq | gt
  · rw [next, if_pos lt]
    refine ⟨good, by simp [h.position_eq], (seen_next _).mpr (.inl h.present), ?_,
      Nat.succ_le_of_lt lt, ?_⟩
    · intro a ha
      rcases (seen_next a).mp ha with ha | rfl
      · exact h.greatest a ha
      · exact Nat.le_of_lt lt
    · intro y
      rw [legal]
      simp only [lt, true_implies]
      omega
  · rw [next, if_neg (by omega), if_pos eq]
    refine ⟨good, by simp [h.position_eq], (seen_next _).mpr (.inl h.present), ?_, h.cutoff_le, ?_⟩
    · intro a ha
      rcases (seen_next a).mp ha with ha | rfl
      · exact h.greatest a ha
      · exact eq.le
    · intro y
      rw [legal, eq]
      simp
  · rw [next, if_neg (by omega), if_neg (by omega)]
    refine ⟨good, by simp [h.position_eq], (seen_next _).mpr (.inr rfl), ?_, gt.le, ?_⟩
    · intro a ha
      rcases (seen_next a).mp ha with ha | rfl
      · exact (h.greatest a ha).trans gt.le
      · exact le_rfl
    · intro y
      rw [legal]
      simp only [gt, true_implies]
      have := h.cutoff_le
      omega

def encoding : Encoding OriginalRightState originalRightBad where
  branches := branches
  realizes := Realizes
  prefixGood := fun _ _ _ h => h.good
  distinct := fun s => by simpa [branches, List.map_map, Function.comp_def] using s.values_nodup
  complete := fun e n s x h => by
    simpa [branches, List.map_map, Function.comp_def] using
      (mem_values s x h.cutoff_le h.maximum_lt).trans (h.good_step x).symm
  advance := fun _ _ s x t h ht => by
    obtain ⟨a, ha, hh⟩ := List.mem_map.mp ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    exact h.advance a ha

theorem initial : Realizes (fun _ => 0) 1 ⟨1, 0, 0⟩ := by
  refine ⟨⟨?_, by simp⟩, rfl, ⟨0, by omega, rfl⟩, ?_, by simp, ?_⟩
  · intro i j k hij hjk hk
    omega
  · rintro a ⟨i, hi, rfl⟩
    simp
  · intro y
    simp only [Nat.zero_le, iff_true]
    intro i j hij hj
    omega

private theorem range_sum (f : ℕ → ℕ) (bound : ℕ) :
    ((List.range bound).map f).sum = ∑ a ∈ Finset.range bound, f a := by
  rw [← List.sum_toFinset f List.nodup_range]
  congr 1
  ext a
  simp

theorem walkCount_eq (steps : ℕ) {e n s} (h : Realizes e n s) :
    walkCount branches steps s = rightCount steps s.gap s.high := by
  induction steps generalizing e n s with
  | zero => rfl
  | succ steps ih =>
    let f := rightCount steps
    have low (a : ℕ) (ha : a < s.gap) :
        f (s.next (s.maximum - 1 - a)).gap (s.next (s.maximum - 1 - a)).high =
          f a (s.high + 1) := by
      have alt : s.maximum - 1 - a < s.maximum := by unfold gap at ha; omega
      have hmax := h.maximum_lt
      simp only [next, if_pos alt, gap, high]
      congr 1 <;> omega
    have same :
        f (s.next s.maximum).gap (s.next s.maximum).high = f s.gap (s.high + 1) := by
      have hmax := h.maximum_lt
      simp only [next, Nat.lt_irrefl, if_false, if_pos rfl, high]
      congr 1
      omega
    have newer (k : ℕ) (hk : k < s.position - s.maximum) :
        f (s.next (s.position - k)).gap (s.next (s.position - k)).high =
          f (s.high + 1 - k) k := by
      have kg : s.maximum < s.position - k := by omega
      have hmax := h.maximum_lt
      simp only [next, if_neg (Nat.not_lt_of_ge (Nat.le_of_lt kg)), if_neg (Nat.ne_of_gt kg),
        gap, high]
      congr 1 <;> omega
    have lowerSum :
        (∑ a ∈ Finset.range s.gap, f (s.next (s.maximum - 1 - a)).gap
          (s.next (s.maximum - 1 - a)).high) = ∑ a ∈ Finset.range s.gap, f a (s.high + 1) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact low a (Finset.mem_range.mp ha)
    have upperSum :
        (∑ k ∈ Finset.range (s.position - s.maximum),
          f (s.next (s.position - k)).gap (s.next (s.position - k)).high) =
          ∑ k ∈ Finset.range (s.high + 1), f (s.high + 1 - k) k := by
      have hmax := h.maximum_lt
      apply Finset.sum_congr (by congr 1; unfold high; omega)
      intro k hk
      exact newer k (Finset.mem_range.mp hk)
    have changeEach :
        (s.values.map (fun x => walkCount branches steps (s.next x))).sum =
          (s.values.map (fun x => f (s.next x).gap (s.next x).high)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      exact ih (h.advance x hx)
    simp only [walkCount, branches, List.map_map, Function.comp_def, changeEach, values,
      List.map_append, List.map_cons, List.sum_append, List.sum_cons, range_sum,
      lowerSum, upperSum, same]
    change _ = rightStep f s.gap s.high
    unfold rightStep
    rw [Finset.sum_range_succ
      (f := fun k => f (s.high + 1 - k) k) (s.high + 1), Nat.sub_self]
    calc
      _ = (∑ k ∈ Finset.range (s.high + 1), f (s.high + 1 - k) k) +
          ∑ a ∈ Finset.range (s.gap + 1), f a (s.high + 1) := by
        rw [Finset.sum_range_succ]
        ac_rfl
      _ = _ := by
        rw [Finset.sum_range_succ']
        ac_rfl

end OriginalRightState

/-- The right class in the original statement is counted by the same
recurrence as the right class used in the generating-function proof. -/
theorem originalRight_count (n : ℕ) :
    avoiderCount originalRightBad (n + 1) = rightCount n 0 0 := by
  rw [OriginalRightState.encoding.count_initial n ⟨1, 0, 0⟩ OriginalRightState.initial]
  exact OriginalRightState.walkCount_eq n OriginalRightState.initial

end Class129
