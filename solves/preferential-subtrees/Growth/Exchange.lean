import Growth.RankClock
import Growth.Graft

/-!
# One exchange gives a strict gain over equal birth ranks

Use equal ranks for two generations, up to a finite cutoff n ≥ 2.
In the first tree watch child 2. In the second tree watch child 1.
If both have to wait longer than R for a first birth, drop both
corresponding rows and replace them by a single row using child 1
in tree one and child 2 in every other tree. Match its children
by rank. The new row avoids both delayed individuals.

The scalar calculation uses the product laws of the clocks. To apply
it to an optimum, the mean measure of the two-generation rule must
satisfy the grafting inequality and the stated path accounting.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped Topology

namespace PA.BirthRate
variable (f : BirthRate) {s R : ℝ} {k n : ℕ}

/-- Discounted mean of the first n rows. Rank 1 has index 0. -/
def rows (k : ℕ) (s : ℝ) (n : ℕ) := ∑ i ∈ range n, (f.fresh s i)^k

/-- Grandchildren in one of the deleted rows. One member of the row
is slow. The other slow individual lies outside the row. -/
def lost (k : ℕ) (s R : ℝ) (n : ℕ) :=
  (f.fresh s 0^k + f.fresh s 1^k) * (expMeasure f.a).real (Set.Ioi R) *
    ∑ j ∈ range n, f.delayed s R j * f.fresh s j^(k-1)

/-- The new row uses neither of the delayed individuals. -/
def added (k : ℕ) (s R : ℝ) (n : ℕ) :=
  f.fresh s 0 * f.fresh s 1^(k-1) * (expMeasure f.a).real (Set.Ioi R)^2 *
    f.rows k s n

/-- Expected weight using only these two generations and the finite
rank cutoff. The baseline is the product of two equal-rank sums. -/
def exchange (k : ℕ) (s R : ℝ) (n : ℕ) :=
  f.rows k s n ^ 2 - f.lost k s R n + f.added k s R n

/-- Conditional gain on the switching event per unit of the
grandchild sum. -/
def bonus (k : ℕ) (s R : ℝ) :=
  f.birth s 1 * f.birth s 2^(k-1) -
    exp (-(s*R)) * (f.birth s 1^k + f.birth s 2^k)

theorem exchange_eq (hs : 0 ≤ s) (hR : 0 ≤ R) (hk : 2 ≤ k) (n : ℕ) :
    f.exchange k s R n = f.rows k s n ^ 2 +
      exp (-(f.a*R))^2 * f.bonus k s R * f.rows k s n := by
  have eq (j : ℕ) : f.delayed s R j * f.fresh s j^(k-1) =
      (exp (-(f.a*R)) * exp (-(s*R))) * f.fresh s j^k := by
    rw [f.delayed_eq hs hR, ← f.fresh_eq hs, add_mul, neg_add, exp_add, mul_assoc,
      ← pow_succ', Nat.sub_add_cancel (by omega)]
  simp only [exchange, lost, added, eq, ← mul_sum, wait_prob f.first hR]
  rw [← rows]
  rw [f.fresh_eq hs 0, f.fresh_eq hs 1, bonus]
  ring

theorem positive_bonus (hs : 0 < s) (k : ℕ) : ∃ R, 0 ≤ R ∧ 0 < f.bonus k s R := by
  let u := f.birth s 1
  let v := f.birth s 2
  have pu : 0 < u := f.birth_positive hs.le 1
  have pv : 0 < v := f.birth_positive hs.le 2
  have grow := tendsto_id.atTop_mul_const hs
  have small := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
  have enough := (small.mul_const (u^k+v^k)).eventually_lt_const
    (show 0 * (u^k+v^k) < u * v^(k-1) by rw [zero_mul]; positivity)
  obtain ⟨R, hr, h⟩ := ((eventually_ge_atTop 0).and enough).exists
  refine ⟨R, hr, sub_pos.mpr ?_⟩
  rw [mul_comm s R]
  exact h

theorem rows_limit (hk : 2 ≤ k) (hs : f.b < k*s) :
    Tendsto (f.rows k s) atTop (𝓝 (f.canonical k s)) := by
  have h : 0 < s := pos_of_mul_pos_right (f.slope.trans_lt hs) (Nat.cast_nonneg _)
  unfold rows
  simp only [f.fresh_eq h.le, canonical]
  exact (f.canonical_sum hk hs).hasSum.tendsto_sum_nat

/-- The positive gap is witnessed by a finite rank cutoff, although
that cutoff may depend on the rates and number of hosts. -/
theorem finite_exchange (hk : 2 ≤ k) (hs : f.b < k*s) (root : f.canonical k s = 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ n : ℕ, 2 ≤ n ∧ 1 < f.exchange k s R n := by
  have hp : 0 < s := pos_of_mul_pos_right (f.slope.trans_lt hs) (Nat.cast_nonneg _)
  obtain ⟨R, hr, pos⟩ := f.positive_bonus hp k
  let a := exp (-(f.a*R))^2 * f.bonus k s R
  have h := f.rows_limit hk hs
  rw [root] at h
  have profit := ((h.pow 2).add (h.const_mul a)).eventually_const_lt
    (show (1:ℝ) < 1^2 + a*1 by simp [a]; positivity)
  obtain ⟨n, hn, gain⟩ := ((eventually_ge_atTop 2).and profit).exists
  exact ⟨R, hr, n, hn, by rw [f.exchange_eq hp.le hr hk]; exact gain⟩

end PA.BirthRate

namespace PA.Frontier
variable {k : ℕ} [NeZero k] {s : ℝ} {f : BirthRate} {F : Mean k f.alpha}

/-- A model obligation. The rule has the indicated marginal path
accounting and can be followed by fresh continuations. The measure
records expected endpoint counts, not probabilities. -/
def SwapLaw (F : Mean k f.alpha) (s : ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ n : ℕ, 2 ≤ n → ∃ ν : Measure (Budget k),
    Graft F 2 ν ∧ Integrable (fun t => exp (-((k*s)*average t))) ν ∧
    (∫ t, exp (-((k*s)*average t)) ∂ν) = f.exchange k s R n

/-- A strict lower bound from the exchange, conditional only on the
grafting and path accounting for this finite family of rules. -/
theorem beats_rank (hk : 2 ≤ k) (hs : f.b < k*s) (root : f.canonical k s = 1)
    (law : SwapLaw F s) : k*s < F.gamma := by
  obtain ⟨R, hR, n, hn, gain⟩ := f.finite_exchange hk hs root
  obtain ⟨ν, graft, hi, he⟩ := law R hR n hn
  exact graft.beats hi (he.symm ▸ gain)

end PA.Frontier
