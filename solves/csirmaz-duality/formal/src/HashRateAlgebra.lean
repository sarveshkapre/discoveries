import HashTypeClass

/-! The fixed multiplicative loss in the simultaneous collision bound becomes
a fixed additive entropy loss. -/
namespace CsirmazAudit
open Real

theorem collision_log_lower {a b c q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hq : 0 < q) :
    min (log a) (log b + log c) - log (2 * q) ≤
      -log (q * (1 / a + 1 / (b * c))) := by
  have hbc : 0 < b * c := mul_pos hb hc
  rw [← Real.log_mul hb.ne' hc.ne']
  have minpos : 0 < min a (b*c) := lt_min ha hbc
  have logs : min (log a) (log (b*c)) = log (min a (b*c)) := by
    rcases le_total a (b*c) with h | h
    · rw [min_eq_left (log_le_log ha h), min_eq_left h]
    · rw [min_eq_right (log_le_log hbc h), min_eq_right h]
  rw [logs]
  have first := one_div_le_one_div_of_le minpos (min_le_left a (b*c))
  have second := one_div_le_one_div_of_le minpos (min_le_right a (b*c))
  have upper :=
    mul_le_mul_of_nonneg_left (add_le_add first second) hq.le
  have rhs : q * (1 / min a (b*c) + 1 / min a (b*c)) =
      2 * q / min a (b*c) := by ring
  rw [rhs] at upper
  have result := Real.log_le_log (by positivity) upper
  rw [Real.log_div (by positivity) minpos.ne'] at result
  linarith

#print axioms collision_log_lower
end CsirmazAudit
