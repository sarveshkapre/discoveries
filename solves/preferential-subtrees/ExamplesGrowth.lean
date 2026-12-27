import Growth

/-!
# Consumers of the growth results

The first three examples are about the original finite model. The
next three isolate real-order moments, the clock estimate and the
danger of selecting a sample with a dependent clock. The seventh example
uses the three branching representation inputs. The last examples
concern the exchange calculation and the deterministic layout.
-/

noncomputable section
open PA PA.Tree PA.Degree PA.Growth
open Real Filter MeasureTheory
open scoped Topology

private theorem edge_optimum : optimum (fork tip tip) (fork tip tip) = 2 := by
  have common : Common (fork tip tip) (fork tip tip) 2 := by
    refine ⟨fork tip tip, List.mem_cons_self, fork tip tip, ?_, ?_⟩
    · exact List.mem_cons_self
    · exact Or.inr ⟨[], [], tip, 1, 1, rfl, rfl, rfl, rfl⟩
  exact le_antisymm (bound (realizes _ _)) (maximal common)

example (q : ℝ) : independentMoment 2 q = (2:ℝ)^q := by
  change (optimum (fork tip tip) (fork tip tip) : ℝ)^q = _
  rw [edge_optimum, Nat.cast_ofNat]

example (g : PA.Tree) (hg : 2 ≤ sz g) :
    hostMoment g (1/2) ≤ (1 + constant) * w g ^ ((1:ℝ)/2 - saving/2) := by
  have le := host_moment_gap g hg (show (0:ℝ) < 1/2 by norm_num)
  rw [loss, min_eq_left (by norm_num), ← mul_div_assoc, mul_one] at le
  exact le

example (n : ℕ) (hn : 2 ≤ n) :
    independentMoment n 4 ≤ (1 + constant) * (n:ℝ) ^ ((4:ℝ) - saving) := by
  simpa only [loss, min_eq_right (by norm_num : (1:ℝ) ≤ 4), mul_one] using
    independent_moment_gap hn (by norm_num : (0:ℝ) < 4)

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- This deterministic process has the stated exponent even for q below one. -/
example (β : ℝ) :
    Tendsto (fun n : ℕ =>
      log (raw μ (fun _ => (n:ℝ)^β) (1/3)) / ((1/3) * log n)) atTop (𝓝 β) := by
  let X (n : ℕ) (_ : Ω) := (n:ℝ)^β
  have high : HighMoments μ X β := by
    intro m
    refine ⟨m, le_rfl, 1, zero_lt_one, ?_⟩
    intro n _
    refine ⟨integrable_const (((n:ℝ)^β)^m), ?_⟩
    simp [Moment.moment, X, scale]
  have low : LowerPowers μ X β := by
    filter_upwards with ω
    intro b hb
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hb.le
  exact high.log_moment_limit (fun _ => measurable_const)
    (fun n _ => ae_of_all _ fun _ => rpow_nonneg (Nat.cast_nonneg n) _)
    low (by norm_num)

example {k : ℕ} [NeZero k] {f : BirthRate} {Z : Ω → Clock.Array k}
    (H : Clock.Rows μ f Z) :
    ∃ b : ℕ, 1/2 ≤ μ.real (Z ⁻¹' Clock.close f k b) := H.allowance
end

/-- Dropping clock independence can lose the entire moment. At
two equiprobable outcomes, arrival holds only on the zero outcome. -/
example : ∃ X Y : Bool → ℝ, X true ≤ Y true ∧
    (1/2) * ((X true ^ 2 + X false ^ 2)/2) > (Y true ^ 2 + Y false ^ 2)/2 := by
  exact ⟨fun b => if b then 0 else 1, fun _ => 0, le_rfl, by norm_num⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

example {f : BirthRate} {F T : Frontier.Mean 2 f.alpha}
    {W : ℕ → Frontier.Budget 2 → Ω → ℝ} {Y : ℝ → Ω → ℝ} {X : ℕ → Ω → ℝ}
    {Z : Ω → Clock.Array 2}
    (D : Trees μ f F T W Y) (E : Edge μ f X Y Z) (R : Repeat μ F X Z) :
    Tendsto (fun n : ℕ => log (∫ ω, X n ω ^ ((3:ℝ)/2) ∂μ) / (3/2 * log n))
      atTop (𝓝 (F.gamma / f.alpha)) :=
  (rate D E R).moment_limit _ (by norm_num)
end

/-- A finite exchange in two uniform trees. -/
example : ∃ R : ℝ, 0 ≤ R ∧ ∃ n : ℕ, 2 ≤ n ∧
    1 < BirthRate.uniform.exchange 2 (BirthRate.uniformRank 2) R n :=
  BirthRate.uniform_exchange le_rfl

/-- In the degree model the comparison uses a root of a convergent
series. The degree exponent is gamma/2. -/
example : ∃ s : ℝ, 1 < 2*s ∧ 2*s < 2 ∧
    (BirthRate.affine 0 (by norm_num)).canonical 2 s = 1 := by
  obtain ⟨s, h⟩ := ((BirthRate.affine 0 (by norm_num)).canonical_root
    (k := 2) le_rfl).exists
  exact ⟨s, by norm_num [BirthRate.affine, BirthRate.alpha] at h ⊢; exact h⟩

/-- Three orientations can charge at most six starts per level. -/
example {n : ℕ} (M : Layout 3 n) (d : ℕ) :
    (M.starts.filter (fun x => M.depth 0 x = d)).card ≤ 6 :=
  M.count 0 d
