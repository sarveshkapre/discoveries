import Variation.Peel

/-!
# The marked branch identity

A size-i branch has intensity 1/i. Given a mark of this size, the
branch and the rest of the tree have the independent uniform laws.
No particular ordering of the children gets this independence claim.
-/

noncomputable section
namespace Variation
open Variation.Tree Finset

private theorem mass_step {n : ℕ} (hn : 0 < n) (b : ℕ → ℝ) :
    b 1 + (∑ i ∈ Ico 1 n, ((i:ℝ)*b (i+1) + ↑(n-i)*b i) / i) =
    (∑ i ∈ Ico 1 (n+1), b i / i) * n := by
  have sub : ∑ i ∈ Ico 1 n, ((i:ℝ)*b (i+1) + ↑(n-i)*b i) / i =
      ∑ i ∈ Ico 1 n, (b (i+1) + (b i / i * n - b i)) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    have a : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
    rw [Nat.cast_sub r.le]
    field_simp
  have ne : (n:ℝ) ≠ 0 := by positivity
  rw [sub, sum_add_distrib, sum_sub_distrib, sum_Ico_add', ← add_assoc,
    ← sum_eq_sum_Ico_succ_bot (show 1 < n+1 by omega), sum_Ico_succ_top hn b,
    ← sum_mul, sum_Ico_succ_top hn, add_mul, div_mul_cancel₀ _ ne]
  ring

theorem pair_grow_left {i : ℕ} (hi : 0 < i) (j : ℕ) (f : Tree → Tree → ℝ) :
    pair i j (fun t u => total t.grow (fun z => f z u)) = i * pair (i+1) j f := by
  simp only [pair, mean.commute, mean.step hi (fun z => mean j (f z)),mean.div]
  rw [mul_div_cancel₀ _ (by positivity : (i:ℝ) ≠ 0)]

theorem pair_grow_right (i : ℕ) {j : ℕ} (hj : 0 < j) (f : Tree → Tree → ℝ) :
    pair i j (fun t u => total u.grow (f t)) = j * pair i (j+1) f := by
  rw [pair.swap, pair.swap i (j+1)]
  exact pair_grow_left hj i (fun a b => f b a)

/-- Delete a marked branch. The remaining order is n−i, counting the root. -/
theorem cut_law (n : ℕ) (f : Tree → Tree → ℝ) :
    mean n (marked f) = ∑ i ∈ Ico 1 n, pair i (n-i) f / i := by
  induction n generalizing f with
  | zero => simp [mean,trees]
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      simp
    have hn : 0 < n := by omega
    let b := fun i => pair i (n+1-i) f
    rw [mean.step hn, mean.div, div_eq_iff (by positivity : (n:ℝ) ≠ 0)]
    simp_rw [marked_grow]
    rw [mean.add, ih, ← mass_step hn b]
    congr 1
    · simp [b,pair]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    rw [pair.add, pair_grow_left (show 0 < i by omega),
      pair_grow_right i (show 0 < n-i by omega)]
    simp only [b, Nat.add_sub_add_right, show n+1-i = n-i+1 by omega]

theorem cut_size_law (n : ℕ) (h : Tree → ℝ) :
    mean n (marked fun x _ => h x) = ∑ i ∈ Ico 1 n, mean i h / i := by
  rw [cut_law]
  refine sum_congr rfl fun i hi => ?_
  have := (mem_Ico.mp hi).2
  simp only [pair,mean.const (show 0 < n-i by omega)]

end Variation
