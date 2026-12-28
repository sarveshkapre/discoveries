import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The divisor-delay recurrence A320357 is subexponential

First, a finite second-moment estimate bounds how often the delay can be
small. A comparison argument for the recurrence then charges a fixed
exponential cost only at these exceptional indices.
-/

namespace DivisorDelay

open Real Filter Finset Topology

/-- The number of positive divisors. -/
def delay (n : ℕ) := n.divisors.card

private lemma positive_delay {n : ℕ} (hn : 0 < n) : 1 ≤ delay n :=
  card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

/-- One unit is charged for each index with fewer than k divisors. -/
def charge (k n : ℕ) : ℝ := if delay n < k then 1 else 0

noncomputable def exceptions (k n : ℕ) : ℝ := ∑ i ∈ range n, charge k (i + 1)

private abbrev Primes := Finset Nat.Primes

private noncomputable def mass (s : Primes) : ℝ := ∑ p ∈ s, 1 / (p.val : ℝ)

private lemma large_mass (b : ℝ) : ∃ s : Primes, b < mass s := by
  by_contra! h
  exact Nat.Primes.not_summable_one_div
    (summable_of_sum_le (by intro p; change (0 : ℝ) ≤ 1 / (p.val : ℝ); positivity) h)

private noncomputable def hit (p : ℕ) (n : ℕ) : ℝ := if p ∣ n then 1 else 0

private noncomputable def hits (s : Primes) (n : ℕ) : ℝ := ∑ p ∈ s, hit p.val n

private lemma hits_le (s : Primes) {n : ℕ} (hn : 0 < n) :
    hits s n ≤ delay n := by
  have hc : (s.filter fun p => p.val ∣ n).card ≤ n.divisors.card := by
    apply card_le_card_of_injOn (fun p : Nat.Primes => p.val)
    · exact fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, hn.ne'⟩
    · exact fun _ _ _ _ he => Subtype.ext he
  unfold hits hit delay
  rw [sum_boole]
  exact_mod_cast hc

private lemma multiples (p n : ℕ) :
    (∑ i ∈ range n, hit p (i + 1)) = ↑(n / p) := by
  unfold hit
  rw [sum_boole, Nat.card_multiples]

private lemma floor_bound (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (n : ℝ) / p - 1 ≤ ↑(n / p) ∧ (↑(n / p) : ℝ) ≤ (n : ℝ) / p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hp']
    have : n ≤ (n / p + 1) * p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / p)]
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n hp
      omega
    exact_mod_cast this
  · rw [le_div_iff₀ hp']
    exact_mod_cast Nat.div_mul_le_self n p

private lemma first_moment (s : Primes) (n : ℕ) :
    n * mass s - s.card ≤ ∑ i ∈ range n, hits s (i + 1) := by
  unfold hits mass
  rw [sum_comm, mul_sum]
  have hb : (s.card : ℝ) = ∑ _ ∈ s, (1 : ℝ) := by simp
  rw [hb, ← sum_sub_distrib]
  apply sum_le_sum
  intro p _
  rw [multiples, ← mul_div_assoc, mul_one]
  exact (floor_bound n p.property.pos).1

private lemma joint (p q : Nat.Primes) (n : ℕ) :
    (∑ i ∈ range n, hit p.val (i + 1) * hit q.val (i + 1)) ≤
      n * (1 / (p.val : ℝ)) * (1 / (q.val : ℝ)) +
      if p = q then n * (1 / (p.val : ℝ)) else 0 := by
  by_cases he : p = q
  · subst q
    rw [if_pos rfl]
    have hh (x : ℕ) : hit p.val x * hit p.val x = hit p.val x := by
      unfold hit
      split <;> simp
    simp only [hh, multiples]
    apply le_add_of_nonneg_of_le (by positivity)
    simpa [div_eq_mul_inv] using (floor_bound n p.property.pos).2
  · rw [if_neg he, add_zero]
    have hc : p.val.Coprime q.val :=
      (Nat.coprime_primes p.property q.property).mpr (fun h => he (Subtype.ext h))
    have hh (x : ℕ) : hit p.val x * hit q.val x = hit (p.val * q.val) x := by
      unfold hit
      have hd : p.val * q.val ∣ x ↔ p.val ∣ x ∧ q.val ∣ x :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [hd]
      split_ifs <;> simp_all
    simp only [hh, multiples, mul_one_div]
    simpa [div_div] using
      (floor_bound n (Nat.mul_pos p.property.pos q.property.pos)).2

private lemma second_moment (s : Primes) (n : ℕ) :
    (∑ i ∈ range n, hits s (i + 1) ^ 2) ≤ n * mass s ^ 2 + n * mass s := by
  have part (p : Nat.Primes) (hp : p ∈ s) :
      (∑ i ∈ range n, hit p.val (i + 1) * hits s (i + 1)) ≤
        n * (1 / (p.val : ℝ)) * mass s + n * (1 / (p.val : ℝ)) := by
    unfold hits mass
    simp only [mul_sum]
    rw [sum_comm]
    apply le_trans (sum_le_sum fun q _ => joint p q n)
    rw [sum_add_distrib, sum_ite_eq_of_mem s p _ hp]
  calc
    _ = ∑ p ∈ s, ∑ i ∈ range n, hit p.val (i + 1) * hits s (i + 1) := by
      rw [sum_comm (s := s)]
      simp only [hits, sq, sum_mul]
    _ ≤ ∑ p ∈ s, (n * (1 / (p.val : ℝ)) * mass s + n * (1 / (p.val : ℝ))) :=
      sum_le_sum part
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, mul_assoc, sq]
      rfl

/-- A finite Turán estimate. Distinct primes have joint count at most n/(pq). -/
private lemma variance (s : Primes) (n : ℕ) :
    (∑ i ∈ range n, (hits s (i + 1) - mass s) ^ 2) ≤
      n * mass s + 2 * mass s * s.card := by
  have hm : 0 ≤ mass s := sum_nonneg fun _ _ => by positivity
  have h := mul_le_mul_of_nonneg_left (first_moment s n) hm
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  linarith [second_moment s n]

private lemma exceptional_bound (s : Primes) {k : ℕ} (hk : 2 * (k : ℝ) ≤ mass s) (n : ℕ) :
    exceptions k n * mass s ^ 2 ≤ 4 * (n * mass s + 2 * mass s * s.card) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (variance s n) (by norm_num : (0 : ℝ) ≤ 4))
  unfold exceptions
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro i _
  unfold charge
  split
  next h =>
    have hu : hits s (i + 1) ≤ k :=
      (hits_le _ (Nat.succ_pos i)).trans (by exact_mod_cast h.le)
    rw [one_mul]
    have hm : 0 ≤ mass s := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have := pow_le_pow_left₀ hm (show mass s ≤ 2 * (mass s - hits s (i + 1)) by linarith) 2
    nlinarith
  · rw [zero_mul]
    positivity

/-- Indices at which the delay stays below any fixed threshold have density zero. -/
theorem rare (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, ∀ n : ℕ, exceptions k n ≤ ε * n + b := by
  obtain ⟨s, hs⟩ := large_mass (max (2 * (k : ℝ)) (4 / ε))
  obtain ⟨hk, he⟩ := max_lt_iff.mp hs
  have hm : 0 < mass s := lt_trans (by positivity) he
  have hd := (div_lt_iff₀ hε).mp he
  refine ⟨8 * s.card / mass s, fun n => ?_⟩
  apply le_of_mul_le_mul_right _ hm
  have hnf := mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg (α := ℝ) n)
  rw [add_mul, div_mul_cancel₀ _ hm.ne']
  have h₁ := exceptional_bound s hk.le n
  have h₂ : exceptions k n * mass s ≤ 4 * n + 8 * s.card := by
    apply le_of_mul_le_mul_right _ hm
    linarith
  linarith

private noncomputable def next (n : ℕ) (prev : ∀ i, i < n → ℕ) : ℕ :=
  if h : n < 2 then 1 else
    prev (n - 1) (by omega) + prev (n - delay n) (by
      have := positive_delay (n := n) (by omega)
      omega)

/-- A320357, indexed from zero. -/
noncomputable def a (n : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) n next

theorem initial {n : ℕ} (h : n < 2) : a n = 1 := by
  rw [a, Nat.strongRecOn_eq]
  simp [next, h]

theorem step {n : ℕ} (hn : 2 ≤ n) : a n = a (n - 1) + a (n - delay n) := by
  unfold a
  rw [Nat.strongRecOn_eq]
  simp [next, not_lt.mpr hn]

private lemma charge_nonneg (k n : ℕ) : 0 ≤ charge k n := by
  unfold charge
  split <;> norm_num

private lemma exceptions_mono (k : ℕ) : Monotone (exceptions k) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [exceptions, sum_range_succ]
  exact le_add_of_nonneg_right (charge_nonneg _ _)

private lemma choose_delay {r : ℝ} (hr : 0 < r) :
    ∃ k : ℕ, exp (-r) + exp (-(r * k)) ≤ 1 := by
  have hlim : Tendsto (fun n : ℕ => exp (-(r * n))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  have h : 0 < 1 - exp (-r) := by
    have : exp (-r) < exp 0 := exp_lt_exp.mpr (by linarith)
    rw [exp_zero] at this
    linarith
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds h)).exists
  exact ⟨k, by linarith⟩

private lemma short_step {k n : ℕ} (hn : 2 ≤ n) (hd : delay n < k) :
    exceptions k n = exceptions k (n - 1) + 1 := by
  cases n with
  | zero => omega
  | succ n => simp only [exceptions, sum_range_succ, Nat.add_sub_cancel, charge, if_pos hd]

/-- At a long delay, the two terms fit under one exponential. At a short
delay, the extra factor exp(1) covers both terms of the recursion. -/
private lemma majorant {r : ℝ} (hr : 0 < r) {k : ℕ}
    (hk : exp (-r) + exp (-(r * k)) ≤ 1) (n : ℕ) :
    (a n : ℝ) ≤ exp (r * n + exceptions k n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · rw [initial h, Nat.cast_one]
      have h₀ : 0 ≤ exceptions k n := sum_nonneg fun _ _ => charge_nonneg _ _
      exact one_le_exp_iff.mpr (by positivity)
    have hn : 2 ≤ n := by omega
    have hd := positive_delay (n := n) (by omega)
    have hu : delay n ≤ n := Nat.card_divisors_le_self n
    rw [step hn, Nat.cast_add]
    refine le_trans (add_le_add (ih (n - 1) (by omega)) (ih (n - delay n) (by omega))) ?_
    by_cases hs : delay n < k
    · have h₁ : n - delay n ≤ n - 1 := by omega
      have h₂ : r * ↑(n - delay n) + exceptions k (n - delay n) ≤
          r * ↑(n - 1) + exceptions k (n - 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) hr.le)
          (exceptions_mono k h₁)
      have h₃ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
      apply le_trans (add_le_add le_rfl (exp_le_exp.mpr h₂))
      rw [← two_mul]
      apply le_trans (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le)
      rw [← exp_add, exp_le_exp, short_step hn hs]
      have h₄ := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.sub_le n 1 : (↑(n - 1) : ℝ) ≤ n) hr.le
      linarith
    · let b := r * n + exceptions k n
      have he₁ : r * ↑(n - 1) + exceptions k (n - 1) ≤ b + -r := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        unfold b
        linarith [exceptions_mono k (Nat.sub_le n 1)]
      have he₂ : r * ↑(n - delay n) + exceptions k (n - delay n) ≤ b + -(r * k) := by
        rw [Nat.cast_sub hu]
        unfold b
        have h₄ : (k : ℝ) ≤ delay n := by exact_mod_cast le_of_not_gt hs
        linarith [mul_le_mul_of_nonneg_left h₄ hr.le, exceptions_mono k (Nat.sub_le n (delay n))]
      apply le_trans (add_le_add (exp_le_exp.mpr he₁) (exp_le_exp.mpr he₂))
      rw [exp_add b, exp_add b, ← mul_add]
      exact mul_le_of_le_one_right (exp_pos _).le hk

/-- No positive fixed exponential rate describes this sequence. -/
theorem subexponential {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (a n : ℝ) / exp (s * n)) atTop (𝓝 0) := by
  have hr : 0 < s / 4 := by positivity
  obtain ⟨k, hk⟩ := choose_delay hr
  obtain ⟨b, hb⟩ := rare k hr
  have hl : Tendsto (fun n : ℕ => exp (-(s / 2 * n))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < s / 2))
  have hu : Tendsto (fun n : ℕ => exp b * exp (-(s / 2 * n))) atTop (𝓝 0) := by
    simpa using hl.const_mul (exp b)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro n
    positivity
  · intro n
    apply le_trans (div_le_div_of_nonneg_right (majorant hr hk n) (exp_pos _).le)
    dsimp only
    rw [← exp_sub, ← exp_add, exp_le_exp]
    linarith [hb n]

/-- The ratio in Zizka's empirical asymptotic actually tends to zero. -/
theorem proposed_ratio :
    Tendsto (fun n : ℕ => (a n : ℝ) / (3.179662855437 * exp (0.3175 * n))) atTop (𝓝 0) := by
  have h := (subexponential (by norm_num : (0 : ℝ) < 0.3175)).div_const 3.179662855437
  simpa only [div_div, mul_comm (exp _), zero_div] using h

theorem refutation :
    ¬Tendsto (fun n : ℕ => (a n : ℝ) / (3.179662855437 * exp (0.3175 * n))) atTop (𝓝 1) := by
  intro h
  exact zero_ne_one (tendsto_nhds_unique proposed_ratio h)

end DivisorDelay
