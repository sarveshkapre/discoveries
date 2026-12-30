module

public import QuetSeries

@[expose] public section

/-!
# Quet's recurrence and the first explicit terms

Statement in terms of a sequence satisfying the original rule on positive
indices. The maximum here runs over the whole sequence, as in the question.
No hypothesis on the zeroth term or on monotonicity is needed.
-/

namespace Quet
open Filter Topology Real Asymptotics

noncomputable section

def FollowsRule (b : ℕ → ℕ) : Prop :=
  b 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ m, IsGreatest {v | ∃ i : ℕ, 1 ≤ i ∧ v = b i ∧ v ≤ n} m ∧ b (n+1) = b n + m

theorem satisfies_rule : FollowsRule a :=
  ⟨one,fun n hn => ⟨inc n,greatest hn,step hn⟩⟩

lemma FollowsRule.index_le {b : ℕ → ℕ} (hb : FollowsRule b) {n : ℕ} (hn : 1 ≤ n) :
    n ≤ b n := by
  induction n, hn using Nat.le_induction with
  | base => exact hb.1.ge
  | succ n hn ih =>
    obtain ⟨m,hm,he⟩ := hb.2 n hn
    have h1 := hm.2 (show 1 ∈ {v | ∃ i : ℕ, 1 ≤ i ∧ v = b i ∧ v ≤ n} from
      ⟨1,le_rfl,hb.1.symm,hn⟩)
    omega

theorem FollowsRule.unique {b : ℕ → ℕ} (hb : FollowsRule b) {n : ℕ} (hn : 1 ≤ n) :
    b n = a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _|n
    · omega
    by_cases hz : n = 0
    · subst n; simpa using hb.1
    have h1 : 1 ≤ n := by omega
    obtain ⟨m,hm,he⟩ := hb.2 n h1
    have heq : m = inc n := by
      apply le_antisymm
      · obtain ⟨i,hi,hf,hl⟩ := hm.1
        have hi' := hb.index_le hi
        exact (greatest h1).2 ⟨i,hi,hf.trans (ih i (by omega) hi),hl⟩
      · obtain ⟨i,hi,hf,hl⟩ := (greatest h1).1
        have hi' : i ≤ a i := increasing.id_le i
        exact hm.2 ⟨i,hi,hf.trans (ih i (by omega) hi).symm,hl⟩
    rw [he,heq,ih n (by omega) h1,step h1]

lemma exp_one : exponent 1 = 5/4 := by norm_num [exponent]

lemma exp_two : exponent 2 = 9/8 := by norm_num [exponent]

lemma exp_three : exponent 3 = 17/16 := by norm_num [exponent]

lemma coeff_one : coeff 1 = -(2:ℝ)^(3/4:ℝ) / 15 := by
  have h : √(2:ℝ) * 2^(5/4:ℝ) = 2 * (2:ℝ)^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      show (1/2:ℝ) + 5/4 = 3/4+1 by norm_num, Real.rpow_add_one (by norm_num),mul_comm]
  rw [coeff, exp_one, exponent_zero, coeff, response]
  linarith only [h]

lemma coeff_two : coeff 2 = (2:ℝ)^(15/8:ℝ) / 270 := by
  have h : (2:ℝ)^(3/4:ℝ) * 2^(9/8:ℝ) = 2^(15/8:ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [coeff, exp_two, exp_one, coeff_one, response]
  linarith only [h]

def secondApprox (n : ℕ) : ℝ :=
  (n:ℝ)^2/2 - √2/3*(n:ℝ)^(3/2:ℝ) + 2^(3/4:ℝ)/15*(n:ℝ)^(5/4:ℝ)

lemma two_terms (n : ℕ) :
    secondApprox n - a n = gap n - approx 2 n := by
  rw [approx_succ,approx_succ,approx_zero,term,term,coeff_one,exp_one,
    exponent_zero,coeff,secondApprox,gap]
  ring

/-- No linear correction to the two terms changes the nonzero next scale. -/
theorem third_limit (c : ℝ) :
    Tendsto (fun n : ℕ => ((a n:ℝ) - (secondApprox n + c*n)) / (n:ℝ)^(9/8:ℝ))
      atTop (𝓝 (-(2:ℝ)^(15/8:ℝ) / 270)) := by
  have h := next_term 2
  rw [coeff_two,exp_two] at h
  have g := (power_quotient (show (1:ℝ) < 9/8 by norm_num)).const_mul c
  simp only [Real.rpow_one,mul_zero] at g
  have f := h.neg.sub g
  rw [sub_zero, ← neg_div] at f
  apply f.congr
  intro n
  rw [← two_terms n]
  ring

/-- In particular this applies with c = −1/6 in the 2017 approximation. -/
theorem linear_drift (c : ℝ) :
    Tendsto (fun n : ℕ => ((a n:ℝ) - (secondApprox n + c*n)) / n) atTop atBot := by
  have hu := (tendsto_rpow_atTop (show (0:ℝ) < 1/8 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hneg : -(2:ℝ)^(15/8:ℝ) / 270 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num)
  apply ((third_limit c).neg_mul_atTop hneg hu).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [show (9/8:ℝ) = 1/8+1 by norm_num, Real.rpow_add_one hn'.ne']
  simp only [Function.comp_apply]
  have hp : 0 < (n:ℝ)^(1/8:ℝ) := by positivity
  field_simp

/-- A caller can start with the stated recurrence, without a block representation. -/
theorem expansion_of_rule {b : ℕ → ℕ} (hb : FollowsRule b) (r : ℕ) :
    ((fun n : ℕ => (n:ℝ)^2/2 - b n - approx r n) =O[atTop]
      (fun n : ℕ => (n:ℝ)^exponent r)) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)^2/2 - b n - approx r n) / (n:ℝ)^exponent r)
      atTop (𝓝 (coeff r)) ∧ 0 < (-1:ℝ)^r * coeff r := by
  refine ⟨(finite_expansion r).congr' ?_ (EventuallyEq.refl _ _),
    (next_term r).congr' ?_,coeff_sign r⟩ <;>
    filter_upwards [eventually_ge_atTop 1] with n hn <;> rw [hb.unique hn,gap]

theorem series_of_rule {b : ℕ → ℕ} (hb : FollowsRule b) :
    (∀ n : ℕ, Summable (fun k => |term k n|)) ∧
    ((fun n : ℕ => (n:ℝ)^2/2-b n-seriesPart n) =O[atTop] (fun n : ℕ => (n:ℝ)*log n)) := by
  refine ⟨absolute_convergence, series_error.congr' ?_ (EventuallyEq.refl _ _)⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hb.unique hn,remainder,gap]

end
end Quet
