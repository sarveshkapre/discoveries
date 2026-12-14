module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Defs

@[expose] public section

namespace Class129

open scoped BigOperators

abbrev Level := ℕ → ℕ → ℕ

/-- The coordinates count unused old choices and fresh choices minus one. -/
def unusedMoves (f : Level) (old fresh : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (fresh + 1), f (old + fresh - k) k) +
  ∑ a ∈ Finset.range old, f a (fresh + 1)

/-- The first component allows new repetitions. The second counts paths on
which a specified marker survives until it is the first value repeated. The
second component indexes the unused choices above that marker. -/
def levels : ℕ → Level × Level
  | 0 => (fun _ _ => 1, fun _ _ => 0)
  | n + 1 =>
    let (previous, previousMarked) := levels n
    let marked : Level := fun old fresh =>
      previous 0 (fresh + 1) + unusedMoves previousMarked old fresh
    (fun old fresh => marked 0 fresh + unusedMoves previous old fresh, marked)

def unmarked (n : ℕ) : Level := (levels n).1

def marked (n : ℕ) : Level := (levels n).2

theorem marked_succ (n old fresh : ℕ) :
    marked (n + 1) old fresh =
      unmarked n 0 (fresh + 1) + unusedMoves (marked n) old fresh := by
  simp [marked, levels, unmarked]

theorem unmarked_succ (n old fresh : ℕ) :
    unmarked (n + 1) old fresh =
      marked (n + 1) 0 fresh + unusedMoves (unmarked n) old fresh := by
  simp [unmarked, marked, levels]

private theorem sum_increments (f df : Level)
    (increment : ∀ old fresh, f (old + 1) fresh = f old fresh + df old fresh)
    (old fresh : ℕ) :
    f old fresh = f 0 fresh + ∑ a ∈ Finset.range old, df a fresh := by
  induction old with
  | zero => simp
  | succ old ih => rw [increment, ih, Finset.sum_range_succ, add_assoc]

theorem unusedMoves_increment (f df : Level)
    (increment : ∀ old fresh, f (old + 1) fresh = f old fresh + df old fresh)
    (old fresh : ℕ) :
    unusedMoves f (old + 1) fresh =
      unusedMoves f old fresh + (f 0 (fresh + 1) + unusedMoves df old fresh) := by
  have vertical :
      (∑ k ∈ Finset.range (fresh + 1), f (old + 1 + fresh - k) k) =
        (∑ k ∈ Finset.range (fresh + 1), f (old + fresh - k) k) +
        ∑ k ∈ Finset.range (fresh + 1), df (old + fresh - k) k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show old + 1 + fresh - k = (old + fresh - k) + 1 by omega, increment]
  unfold unusedMoves
  rw [vertical, Finset.sum_range_succ (f := fun a => f a (fresh + 1)) old,
    sum_increments f df increment old (fresh + 1)]
  ac_rfl

/-- One extra unused old choice contributes exactly the marked count. -/
theorem unmarked_increment (n old fresh : ℕ) :
    unmarked n (old + 1) fresh = unmarked n old fresh + marked n old fresh := by
  induction n generalizing old fresh with
  | zero => rfl
  | succ n ih =>
    rw [unmarked_succ n (old + 1), unmarked_succ n old,
      unusedMoves_increment _ _ ih, marked_succ n old, add_assoc]

/-- An older marker is represented by the number of unused values above it. -/
def survivingMarkers (skipped : ℕ) (markers : List ℕ) : List ℕ :=
  markers.filterMap fun above => if skipped < above then some (above - 1 - skipped) else none

def markerSum (f : ℕ → ℕ) (markers : List ℕ) : ℕ := (markers.map f).sum

private theorem sum_survivingMarkers (f : ℕ → ℕ) (skipped : ℕ) (markers : List ℕ) :
    markerSum f (survivingMarkers skipped markers) =
      markerSum (fun above => if skipped < above then f (above - 1 - skipped) else 0) markers := by
  induction markers with
  | nil => rfl
  | cons above markers ih =>
    change markerSum f (List.filterMap _ (above :: markers)) = _
    rw [List.filterMap_cons]
    by_cases survives : skipped < above
    · rw [if_pos survives]
      change f (above - 1 - skipped) + markerSum f (survivingMarkers skipped markers) =
        (if skipped < above then f (above - 1 - skipped) else 0) + _
      rw [if_pos survives, ih]
      rfl
    · rw [if_neg survives]
      change markerSum f (survivingMarkers skipped markers) =
        (if skipped < above then f (above - 1 - skipped) else 0) + _
      rw [if_neg survives, zero_add, ih]
      rfl

private theorem sum_over_markers (f : ℕ → ℕ → ℕ) (bound : ℕ) (markers : List ℕ) :
    (∑ i ∈ Finset.range bound, markerSum (f i) markers) =
      markerSum (fun above => ∑ i ∈ Finset.range bound, f i above) markers := by
  induction markers with
  | nil => simp [markerSum]
  | cons above markers ih =>
    simpa only [markerSum, List.map_cons, List.sum_cons, Finset.sum_add_distrib] using
      congrArg ((∑ i ∈ Finset.range bound, f i above) + ·) ih

private theorem markerSum_add (f g : ℕ → ℕ) (markers : List ℕ) :
    markerSum (fun above => f above + g above) markers = markerSum f markers + markerSum g markers := by
  induction markers with
  | nil => rfl
  | cons above markers ih =>
    change (f above + g above) + markerSum (fun above => f above + g above) markers =
      (f above + markerSum f markers) + (g above + markerSum g markers)
    rw [ih]
    ac_rfl

private theorem markerSum_const (c : ℕ) (markers : List ℕ) :
    markerSum (fun _ => c) markers = markers.length * c := by
  induction markers with
  | nil => simp [markerSum]
  | cons above markers ih =>
    change c + markerSum (fun _ => c) markers = (markers.length + 1) * c
    rw [ih, Nat.add_mul]
    omega

private theorem marked_cuts (f : ℕ → ℕ) (old above : ℕ) (hle : above ≤ old) :
    (∑ skipped ∈ Finset.range old, if skipped < above then f (above - 1 - skipped) else 0) =
      ∑ a ∈ Finset.range above, f a := by
  calc
    _ = ∑ skipped ∈ Finset.range above,
        if skipped < above then f (above - 1 - skipped) else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hle)
      intro i _ hi
      rw [if_neg (fun h => hi (Finset.mem_range.mpr h))]
    _ = ∑ skipped ∈ Finset.range above, f (above - 1 - skipped) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (Finset.mem_range.mp hi)]
    _ = _ := Finset.sum_range_reflect f above

/-- Full gap counting retains every marker below the top marker. A choice
of any existing marker resets the old part to just one marker. -/
def fullCount : ℕ → ℕ → ℕ → List ℕ → ℕ
  | 0, _, _, _ => 1
  | n + 1, old, fresh, markers =>
    (markers.length + 1) * fullCount n 0 (fresh + 1) [] +
    (∑ k ∈ Finset.range (fresh + 1),
      fullCount n (old + fresh - k) k ((fresh - k) :: markers.map (· + (fresh - k)))) +
    ∑ skipped ∈ Finset.range old,
      fullCount n (old - 1 - skipped) (fresh + 1) (survivingMarkers skipped markers)

private theorem survivingMarkers_bound (markers : List ℕ) (old skipped : ℕ)
    (bounded : ∀ a ∈ markers, a ≤ old) :
    ∀ a ∈ survivingMarkers skipped markers, a ≤ old - 1 - skipped := by
  intro a ha
  unfold survivingMarkers at ha
  obtain ⟨above, member, h⟩ := List.mem_filterMap.mp ha
  split at h
  · have hb := bounded above member
    have he := Option.some.inj h
    omega
  · contradiction

private theorem markerSum_marked_succ (n old fresh : ℕ) (markers : List ℕ)
    (bounded : ∀ a ∈ markers, a ≤ old) :
    markerSum (fun a => marked (n + 1) a fresh) markers =
      markers.length * unmarked n 0 (fresh + 1) +
      (∑ k ∈ Finset.range (fresh + 1),
        markerSum (fun a => marked n (a + (fresh - k)) k) markers) +
      ∑ skipped ∈ Finset.range old,
        markerSum (fun a => marked n a (fresh + 1)) (survivingMarkers skipped markers) := by
  simp_rw [marked_succ, unusedMoves, ← add_assoc, markerSum_add, markerSum_const]
  rw [sum_over_markers]
  simp_rw [sum_survivingMarkers]
  rw [sum_over_markers]
  have vertical :
      markerSum (fun a => ∑ k ∈ Finset.range (fresh + 1), marked n (a + fresh - k) k) markers =
      markerSum (fun a => ∑ k ∈ Finset.range (fresh + 1), marked n (a + (fresh - k)) k) markers := by
    congr 1
    funext a
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show a + fresh - k = a + (fresh - k) by omega]
  rw [vertical]
  congr 1
  unfold markerSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact (marked_cuts (fun b => marked n b (fresh + 1)) old a (bounded a ha)).symm

/-- Each path either belongs to the top-marker computation or first repeats
one of the listed older markers. This identity holds at every depth. -/
theorem fullCount_eq (n old fresh : ℕ) (markers : List ℕ)
    (bounded : ∀ a ∈ markers, a ≤ old) :
    fullCount n old fresh markers =
      unmarked n old fresh + markerSum (fun a => marked n a fresh) markers := by
  induction n generalizing old fresh markers with
  | zero => simp [fullCount, unmarked, marked, levels, markerSum_const]
  | succ n ih =>
    have freshCases :
        (∑ k ∈ Finset.range (fresh + 1),
          fullCount n (old + fresh - k) k ((fresh - k) :: markers.map (· + (fresh - k)))) =
          ∑ k ∈ Finset.range (fresh + 1),
            (unmarked n (old + fresh - k) k + marked n (fresh - k) k +
              markerSum (fun a => marked n (a + (fresh - k)) k) markers) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [ih _ _ _]
      · simp [markerSum, Function.comp_def, add_assoc]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · omega
        obtain ⟨above, hmem, rfl⟩ := List.mem_map.mp ha
        have h := bounded above hmem
        omega
    have cuts :
        (∑ skipped ∈ Finset.range old,
          fullCount n (old - 1 - skipped) (fresh + 1) (survivingMarkers skipped markers)) =
          (∑ a ∈ Finset.range old, unmarked n a (fresh + 1)) +
          ∑ skipped ∈ Finset.range old,
            markerSum (fun a => marked n a (fresh + 1)) (survivingMarkers skipped markers) := by
      rw [← Finset.sum_range_reflect (fun a => unmarked n a (fresh + 1)) old,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro skipped _
      exact ih _ _ _ (survivingMarkers_bound markers old skipped bounded)
    have reset : fullCount n 0 (fresh + 1) [] = unmarked n 0 (fresh + 1) := by
      simpa [markerSum] using ih 0 (fresh + 1) [] (by simp)
    rw [fullCount, reset, freshCases, cuts, unmarked_succ,
      markerSum_marked_succ n old fresh markers bounded, marked_succ n 0]
    simp only [unusedMoves, Finset.sum_add_distrib, Finset.range_zero, Finset.sum_empty,
      Nat.zero_add, add_zero, Nat.add_mul, one_mul]
    ac_rfl

theorem fullCount_empty (n fresh : ℕ) : fullCount n 0 fresh [] = unmarked n 0 fresh := by
  simpa [markerSum] using fullCount_eq n 0 fresh [] (by simp)

/-- A right state stores the gap between the two largest values and the
number of allowed choices at least as large as the maximum, minus two. -/
def rightStep {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) (gap high : ℕ) : R :=
  (∑ k ∈ Finset.range (high + 2), f (high + 1 - k) k) +
  ∑ a ∈ Finset.range gap, f (a + 1) (high + 1)

def rightCount : ℕ → Level
  | 0 => fun _ _ => 1
  | n + 1 => rightStep (rightCount n)

/-- The two transition operators have the same boundary row. Their input
tables can differ away from the boundary after two or more moves. -/
theorem unmarked_boundary (n high : ℕ) :
    unmarked (n + 1) 0 high = rightStep (unmarked n) 0 high := by
  have vertical :
      (∑ k ∈ Finset.range (high + 1), unmarked n (high + 1 - k) k) =
        (∑ k ∈ Finset.range (high + 1), unmarked n (high - k) k) +
        ∑ k ∈ Finset.range (high + 1), marked n (high - k) k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show high + 1 - k = high - k + 1 by omega, unmarked_increment]
  rw [unmarked_succ, marked_succ]
  simp only [unusedMoves, Nat.zero_add, Finset.range_zero, Finset.sum_empty, add_zero]
  unfold rightStep
  rw [Finset.sum_range_succ (f := fun k => unmarked n (high + 1 - k) k) (high + 1), vertical]
  simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_self, add_zero]
  ac_rfl

/-- The right-side iterative kernel at z = 4/27, with derivatives in its
starting argument. Values at step j are v_j, -(s-1) z^j ∏_{i<j} v_i^2,
and W_j. Slopes use the product and chain rules. -/
structure KernelAtCriticalPoint where
  argument : ℚ
  argumentSlope : ℚ
  weight : ℚ
  weightSlope : ℚ
  value : ℚ
  valueSlope : ℚ

def criticalKernelStep (state : KernelAtCriticalPoint) : KernelAtCriticalPoint :=
  let z : ℚ := 4 / 27
  let next := 1 / (1 - z * state.argument)
  let nextSlope := z * next ^ 2 * state.argumentSlope
  let factor := state.weight * next
  let factorSlope := state.weightSlope * next + state.weight * nextSlope
  let difference := state.value - state.argument ^ 2
  let differenceSlope := state.valueSlope - 2 * state.argument * state.argumentSlope
  ⟨next, nextSlope, z * state.weight * state.argument ^ 2,
    z * (state.weightSlope * state.argument ^ 2 + 2 * state.weight * state.argument * state.argumentSlope),
    state.value + factor * difference,
    state.valueSlope + factorSlope * difference + factor * differenceSlope⟩

def criticalKernel : ℕ → KernelAtCriticalPoint
  | 0 => ⟨3 / 2, 1, -(1 / 2), -1, 81 / 16, 27 / 2⟩
  | n + 1 => criticalKernelStep (criticalKernel n)

/-- The positive finite derivative and the exact tail margin used in the
square-root asymptotic proof. -/
theorem critical_derivative_margin :
    (4 : ℚ) / 5 < (criticalKernel 10).valueSlope ∧
      (920 : ℚ) * (2 / 5) ^ 10 < 1 / 10 := by
  decide +kernel

end Class129
