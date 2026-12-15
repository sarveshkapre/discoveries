import Mathlib.Tactic

/-! Uniform remainder for sampling distinct indices.
    Integers beyond the end of the population give zero by convention. -/

namespace DistinctIndices

def keep (xs : List ℝ) : ℝ := (xs.map (fun x ↦ 1 - x)).prod

theorem error (xs : List ℝ) (hx : ∀ t ∈ xs, 0 ≤ t ∧ t ≤ 1) :
    0 ≤ keep xs - 1 + xs.sum ∧
    2 * (keep xs - 1 + xs.sum) ≤ xs.sum ^ 2 - (xs.map (fun x ↦ x^2)).sum := by
  induction xs with
  | nil => norm_num [keep]
  | cons a xs ih =>
    obtain ⟨ha,ha'⟩ := hx a (by simp)
    obtain ⟨lo,hi⟩ := ih (fun x h => hx x (by simp [h]))
    have hs : 0 ≤ xs.sum := List.sum_nonneg (fun t h => (hx t (by simp [h])).1)
    have iden : keep (a :: xs) - 1 + (a :: xs).sum =
        (1-a)*(keep xs - 1 + xs.sum) + a*xs.sum := by simp [keep]; ring
    rw [iden]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha') lo) (mul_nonneg ha hs)
    · simp only [List.sum_cons,List.map_cons]
      linarith only [hi, mul_nonneg ha lo]

noncomputable def risks (n r : ℕ) : List ℝ := (List.range r).map (fun i : ℕ => (i:ℝ) / n)

theorem sum_risks (n r : ℕ) :
    (risks n r).sum = (r:ℝ) * (r - (1:ℝ)) / (2*n) := by
  induction r with
  | zero => simp [risks]
  | succ r ih =>
    have cons : risks n (r+1) = risks n r ++ [(r:ℝ)/n] := by
      simp [risks, List.range_succ]
    rw [cons, List.sum_append, ih]
    simp only [List.sum_cons,List.sum_nil,add_zero,Nat.cast_add,Nat.cast_one]
    ring

noncomputable def distinctProb (n r : ℕ) : ℝ := if r ≤ n then keep (risks n r) else 0

theorem probability_bound (n r : ℕ) (hn : 0 < n) :
    let s := (r:ℝ) * (r - (1:ℝ)) / (2*n)
    0 ≤ distinctProb n r - 1 + s ∧ 2 * (distinctProb n r - 1 + s) ≤ s^2 := by
  dsimp only
  unfold distinctProb
  split
  next hr =>
    have hx : ∀ t ∈ risks n r, 0 ≤ t ∧ t ≤ 1 := by
      intro t ht
      unfold risks at ht
      obtain ⟨i,hi,rfl⟩ := (List.mem_map (f := fun i : ℕ => (i : ℝ) / n)).mp ht
      have hin : (i : ℕ) ≤ n := le_trans (Nat.le_of_lt (List.mem_range.mp hi)) hr
      exact ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < n)).2 (by exact_mod_cast hin)⟩
    rw [← sum_risks n r]
    obtain ⟨lo,hi⟩ := error _ hx
    refine ⟨lo,hi.trans (sub_le_self _ ?_)⟩
    apply List.sum_nonneg
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact sq_nonneg _
  next hr =>
    have h1 : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    have h2 : (n:ℝ) ≤ r - (1:ℝ) := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show n + 1 ≤ r by omega)
    constructor
    · have h : (1:ℝ) ≤ (r:ℝ) * (r - (1:ℝ)) / (2*n) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    · nlinarith [sq_nonneg ((r:ℝ) * (r - (1:ℝ)) / (2*n) - 1)]

#print axioms error
#print axioms sum_risks
#print axioms probability_bound

end DistinctIndices
