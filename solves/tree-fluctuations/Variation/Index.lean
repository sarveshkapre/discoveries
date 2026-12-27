import Variation.Restart
import Variation.Gap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A variational formula in finite sizes

A number belongs to `rates` when a fixed integer scale factor earns
that exponent from every initial order at least two. Growing all old
pairs gives candidates for this set. Conversely, any such gain can be
iterated. Thus its supremum bounds the mean without a logarithmic loss.
-/

noncomputable section
namespace Variation
open Real Filter

def GainAt (B : ℕ) (b : ℝ) := 2 ≤ B ∧
  ∀ n : ℕ, 2 ≤ n → (B:ℝ)^b * r n n ≤ r (B*n) (B*n)

def rates : Set ℝ := {b | ∃ B, GainAt B b}

def γ := sSup rates

theorem GainAt.powers {B : ℕ} {b : ℝ} (h : GainAt B b) (k : ℕ) :
    ((B:ℝ)^b)^k ≤ r (B^k*2) (B^k*2) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mul]; exact r_one (by decide) (by decide)
  | succ k ih =>
    have z : 0 < B := lt_of_lt_of_le (by decide) h.1
    have u : 2 ≤ B^k*2 := Nat.le_mul_of_pos_left 2 (by positivity)
    rw [pow_succ',pow_succ',mul_assoc (a := B)]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (h.2 _ u)

theorem rates_below {d C : ℝ} (f : ∀ n : ℕ, 0 < n → r n n ≤ C*(n:ℝ)^d)
    {b : ℝ} (h : b ∈ rates) : b ≤ d := by
  obtain ⟨B,g⟩ := h
  have hi := g.1
  have z : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B by omega)
  have p := zero_lt_one.trans z
  by_contra! u
  have e : 1 < (B:ℝ)^b / (B:ℝ)^d :=
    (one_lt_div (by positivity)).mpr (rpow_lt_rpow_of_exponent_lt z u)
  obtain ⟨k,w⟩ := pow_unbounded_of_one_lt (C*(2:ℝ)^d) e
  rw [div_pow, lt_div_iff₀ (by positivity)] at w
  have : 0 < B := by omega
  have v := (g.powers k).trans (f _ (by positivity))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_rpow (by positivity) (by norm_num),
    ← Real.rpow_natCast_mul p.le, mul_comm (k:ℝ) d, Real.rpow_mul_natCast p.le] at v
  linarith only [v,w]

theorem rates_bdd : BddAbove rates := by
  obtain ⟨d,C,_,_,_,f⟩ := Gap.saving
  exact ⟨d,fun _ h => rates_below f h⟩

theorem rates_pos : ∃ b ∈ rates, 0 < b := by
  have p : 0 < log 2 := log_pos (by norm_num)
  have q : 0 < log (5/4) := log_pos (by norm_num)
  refine ⟨log (5/4) / log 2, ⟨2,le_rfl,fun n hn => ?_⟩,by positivity⟩
  have z : 0 < n := by omega
  have u := growth z z n n
  have t : Tree.hit n n = 1/2 := by
    unfold Tree.hit
    field_simp
    ring
  rw [t] at u
  rw [two_mul]
  rw [Nat.cast_ofNat, rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    mul_div_cancel₀ _ p.ne', exp_log (by norm_num : (0:ℝ) < 5/4)]
  norm_num at u
  exact u

theorem γ_pos : 0 < γ := by
  obtain ⟨b,h,p⟩ := rates_pos
  exact p.trans_le (le_csSup rates_bdd h)

theorem γ_lt_one : γ < 1 := by
  obtain ⟨b,h,_⟩ := rates_pos
  obtain ⟨d,C,_,hd,_,f⟩ := Gap.saving
  exact lt_of_le_of_lt (csSup_le ⟨b,h⟩ fun _ u => rates_below f u) hd

theorem below_rate {b : ℝ} (h : b < γ) : ∃ B, GainAt B b := by
  obtain ⟨d,f,_⟩ := rates_pos
  obtain ⟨v,⟨B,p⟩,w⟩ := exists_lt_of_lt_csSup (s := rates) ⟨d,f⟩ h
  refine ⟨B,p.1,fun n hn => le_trans ?_ (p.2 n hn)⟩
  have z := p.1
  have hi : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B by omega)
  exact mul_le_mul_of_nonneg_right (rpow_lt_rpow_of_exponent_lt hi w).le (r_nonneg _ _)

/-- Block sizes in the variational lower bound are actual finite trees. -/
theorem block_rate {m : ℕ} (hm : 0 < m) :
    log (r m m / 4) / log (2*m) ∈ rates := by
  have p : 1 < 2*(m:ℝ) := by exact_mod_cast (show 1 < 2*m by omega)
  have z : 0 < r m m := zero_lt_one.trans_le (r_one hm hm)
  refine ⟨2*m,by omega,fun n hn => ?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,rpow_def_of_pos (by positivity),
    mul_div_cancel₀ _ (log_pos p).ne',exp_log (by positivity)]
  exact multiply_mean hm hn

/-- Log-free upper bound at the limiting exponent. -/
theorem sharp_mean {m : ℕ} (hm : 0 < m) :
    r m m ≤ (4*2^γ)*(m:ℝ)^γ := by
  have p : 1 < 2*(m:ℝ) := by exact_mod_cast (show 1 < 2*m by omega)
  have z : 0 < r m m := zero_lt_one.trans_le (r_one hm hm)
  have a : log (r m m / 4) / log (2*m) ≤ γ := le_csSup rates_bdd (block_rate hm)
  rw [div_le_iff₀ (log_pos p),mul_comm γ,log_le_iff_le_exp (by positivity),
    ← rpow_def_of_pos (by positivity),mul_rpow (by norm_num) (by positivity),
    div_le_iff₀ (by norm_num)] at a
  linarith only [a]

end Variation
