import Growth.Variational
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-!
# The sharp exponent for expected frontiers

An arbitrary block can be repeated as many times as fit in the clock.
Losing at most one block at the end has a bounded logarithmic cost.
The quantity here is a supremum of means, **before** seeing a sample.
-/

open Finset Filter Real
open scoped NNReal Topology
noncomputable section

namespace PA.Frontier.Mean

variable {k : ℕ} [NeZero k] {α : ℝ} (F : Mean k α)

/-- Best expected count when the depth is fixed in advance. -/
def envelope (t : ℝ≥0) : ℝ := ⨆ h, F.value h (diagonal k t)

theorem le_envelope (h : ℕ) (t : ℝ≥0) : F.value h (diagonal k t) ≤ F.envelope t :=
  le_ciSup (f := fun r => F.value r (diagonal k t))
    ⟨exp (F.gamma * t), by rintro _ ⟨r, rfl⟩; exact F.diagonal_le r t⟩ h

theorem one_le_envelope (t : ℝ≥0) : 1 ≤ F.envelope t := by
  simpa only [F.initial] using F.le_envelope 0 t

theorem envelope_le (t : ℝ≥0) : F.envelope t ≤ exp (F.gamma * t) :=
  ciSup_le (fun h => F.diagonal_le h t)

/-- Padding with a zero-depth block is enough for monotonicity. -/
theorem mono_time (h : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    F.value h (diagonal k s) ≤ F.value h (diagonal k t) := by
  have pad : diagonal k s + diagonal k (t - s) = diagonal k t := by
    funext i
    exact add_tsub_cancel_of_le hst
  simpa only [F.initial, mul_one, add_zero, pad] using
    F.concatenate h 0 (diagonal k s) (diagonal k (t - s))

/-- Repeat the block `b` times and ignore the remaining time. -/
theorem repeats_le {b h : ℕ} {s t : ℝ≥0} (fit : b * s ≤ t) :
    F.value h (diagonal k s) ^ b ≤ F.envelope t := by
  refine le_trans ?_ ((F.mono_time (b*h) fit).trans (F.le_envelope _ _))
  have time : (∑ _i ∈ range b, diagonal k s) = diagonal k (b * s) := by
    ext i
    simp [Finset.sum_apply, diagonal, nsmul_eq_mul]
  have repeated := F.product_le (range b) h (fun _ => diagonal k s)
  simpa only [time, prod_const, card_range] using repeated

/-- Every exponent below the supremum is exceeded by a block
whose expected number of endpoints is greater than one. -/
theorem exists_block {r : ℝ} (hr : r < F.gamma) :
    ∃ (h : ℕ) (s : ℝ≥0), 0 < h ∧ 0 < s ∧ 1 < F.value h (diagonal k s) ∧
      r < log (F.value h (diagonal k s)) / s := by
  obtain ⟨x, hx, _⟩ := F.positive_rate
  obtain ⟨w, ⟨h, s, hh, hs, rfl⟩, hw⟩ := exists_lt_of_lt_csSup
    (s := F.rates) ⟨x, hx⟩ (max_lt hr F.gamma_pos)
  refine ⟨h, s, hh, hs, ?_, (le_max_left _ _).trans_lt hw⟩
  · have ht : (0 : ℝ) < s := by exact_mod_cast hs
    have pos := (lt_div_iff₀ ht).mp ((le_max_right _ _).trans_lt hw)
    rw [zero_mul] at pos
    rcases (F.nonneg h (diagonal k s)).eq_or_lt with he | he
    · rw [← he, log_zero] at pos
      exact (lt_irrefl _ pos).elim
    · exact (Real.log_pos_iff he.le).mp pos

/-- Losing less than one block costs at most one block's logarithm. -/
theorem log_envelope_lower {h : ℕ} {s : ℝ≥0} (hs : 0 < s)
    (hx : 1 < F.value h (diagonal k s)) (t : ℝ≥0) :
    log (F.value h (diagonal k s)) / s * t - log (F.value h (diagonal k s))
      ≤ log (F.envelope t) := by
  let b := ⌊(t : ℝ) / s⌋₊
  have ht : (0 : ℝ) < s := by exact_mod_cast hs
  have fit : (b : ℝ≥0) * s ≤ t := by
    apply NNReal.coe_le_coe.mp
    push_cast
    exact (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have rep := log_le_log (pow_pos (zero_lt_one.trans hx) b) (F.repeats_le (h:=h) fit)
  rw [log_pow] at rep
  have round : (t : ℝ) / s < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  apply le_trans _ rep
  rw [div_mul_eq_mul_div, mul_div_assoc]
  nlinarith only [mul_le_mul_of_nonneg_left round.le (log_nonneg hx.le)]

/-- The envelope attains the variational exponent in the limit, even
when observed at an arbitrary sequence of times tending to infinity. -/
theorem tendsto_log_envelope {ι : Type*} {l : Filter ι} {t : ι → ℝ≥0}
    (ht : Tendsto (fun i => (t i : ℝ)) l atTop) :
    Tendsto (fun i => log (F.envelope (t i)) / t i) l (𝓝 F.gamma) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨h, s, _, hs, hx, gain⟩ := F.exists_block hr
    have cost := (tendsto_const_nhds (x := log (F.value h (diagonal k s)))).div_atTop ht
    filter_upwards [cost.eventually_lt_const (sub_pos.mpr gain), ht.eventually (eventually_gt_atTop 0)]
      with i hi hi'
    have lower := div_le_div_of_nonneg_right (F.log_envelope_lower hs hx (t i)) hi'.le
    rw [sub_div, mul_div_cancel_right₀ _ hi'.ne'] at lower
    exact lt_of_lt_of_le (by linarith) lower
  · intro r hr
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    refine lt_of_le_of_lt ((div_le_iff₀ hi).mpr ?_) hr
    exact (log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (F.one_le_envelope _))).mpr
      (F.envelope_le _)

end PA.Frontier.Mean
