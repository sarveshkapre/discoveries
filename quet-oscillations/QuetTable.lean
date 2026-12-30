module

public import QuetRate

@[expose] public section

/-!
# The correction from a prefix

A table may contain arbitrary numbers outside the prescribed range.
Only pairs of consecutive entries in the prefix can enter a bracket.
All the integrals are local, including when power means are composed.
-/

namespace Quet
open Real Filter Topology Set Finset Means Asymptotics
noncomputable section

/-- Locality requires no global regularity outside the interval. -/
lemma Means.cascade_eqOn {f g : ℝ → ℝ} {x : ℝ} (h : EqOn f g (Icc 1 x))
    (k : ℕ) (a : ℝ) : EqOn (cascade a k f) (cascade a k g) (Icc 1 x) := by
  induction k generalizing f g a with
  | zero => exact h
  | succ k ih =>
    rw [cascade,cascade]
    apply ih
    intro y hy
    have hp : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    rw [cut,cut,h hy,avg,avg,ite_eq_left hp,ite_eq_left hp]
    congr 2
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hy.1] at ht
    dsimp only
    rw [h ⟨ht.1,ht.2.trans hy.2⟩]

def PrefixOf (n : ℕ) (v b : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → (i:ℝ) ≤ 4*√n → v i = b i

def Brackets (n : ℕ) (v : ℕ → ℕ) (t : ℝ) (p : ℕ) : Prop :=
  1 ≤ p ∧ (p:ℝ)+1 ≤ 4*√n ∧ (v p:ℝ) ≤ clock t ∧ clock t < v (p+1)

/-- The centered parabola at the scale t, computed from v alone. -/
def fromTable (n : ℕ) (v : ℕ → ℕ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ p, Brackets n v t p then
      let p := h.choose
      phase ((clock t - v p)/((v (p+1):ℝ) - v p)) + 1/6
    else 0

lemma bracket_eq {b v : ℕ → ℕ} {n : ℕ} (hv : PrefixOf n v b)
    {p : ℕ} (hp : 1 ≤ p) (hu : (p:ℝ)+1 ≤ 4*√n) :
    v p = b p ∧ v (p+1) = b (p+1) :=
  ⟨hv p hp (by linarith),hv (p+1) (by omega) (by simpa using hu)⟩

lemma fromTable_correct {b v : ℕ → ℕ} (hb : FollowsRule b) {n : ℕ} (hn : 3 ≤ n)
    (hv : PrefixOf n v b) (i : ℕ) :
    EqOn (fromTable n v) ripple (Icc 1 (zoom (start n) i)) := by
  intro t ht
  obtain ⟨p,hp,hu,hl,hr,_⟩ := prefix_of_rule hb hn i ht.1 ht.2
  have hex : ∃ q, Brackets n v t q := by
    obtain ⟨h₁,h₂⟩ := bracket_eq hv hp hu
    exact ⟨p,hp,hu,h₁.symm ▸ hl,h₂.symm ▸ hr⟩
  have hc : Cell (clock t) hex.choose := by
    obtain ⟨hq,hbound,hleft,hright⟩ := hex.choose_spec
    obtain ⟨ha,hb'⟩ := bracket_eq hv hq hbound
    rw [ha,hb.unique hq] at hleft
    rw [hb',hb.unique (show 1 ≤ hex.choose + 1 by omega)] at hright
    exact ⟨hq,hleft,hright⟩
  obtain ⟨h₁,h₂⟩ := bracket_eq hv hc.1 hex.choose_spec.2.1
  rw [fromTable,dite_eq_left hex,ripple,centered,wave_cell hc]
  dsimp only [arc]
  rw [h₁,h₂,hb.unique hc.1,hb.unique (show 1 ≤ hex.choose+1 by omega),
    step_cast hc.1,add_sub_cancel_left]

/-- Use the table for the point values and for both transition means. -/
def tableCorrection (n : ℕ) (v : ℕ → ℕ) : ℝ :=
  let x := start n
  let r := depth x - 1
  let R := fromTable n v
  let M := fun i => cascade 2 i (R - fun _ => 1/18) (zoom x i)
  (∑ i ∈ range r, (-1:ℝ)^i * R (zoom x i)) - 1/18 + (-1:ℝ)^r * (M r - M (r+1))

theorem table_correct {b v : ℕ → ℕ} (hb : FollowsRule b) {n : ℕ} (hn : 3 ≤ n)
    (hv : PrefixOf n v b) : tableCorrection n v = oscillation (start n) := by
  have h1 (i : ℕ) : zoom (start n) i ∈ Icc 1 (zoom (start n) i) :=
    ⟨zoom_ge (start_ge hn) i,le_rfl⟩
  have h2 (i : ℕ) : cascade 2 i (fromTable n v - fun _ => 1/18) (zoom (start n) i) =
      mix (start n) i := by
    have h : EqOn (fromTable n v - fun _ => 1/18) carrier (Icc 1 (zoom (start n) i)) := by
      intro t ht
      simp only [carrier,Pi.sub_apply,fromTable_correct hb hn hv i ht]
    exact Means.cascade_eqOn h i 2 (h1 i)
  unfold tableCorrection oscillation waveSum
  dsimp only
  rw [h2,h2]
  congr 2
  exact sum_congr rfl (fun i _ => congrArg (fun y => (-1:ℝ)^i * y)
    (fromTable_correct hb hn hv i (h1 i)))

/-- The constant and the cutoff are uniform over every completion of every
correct prefix. The input sequence need only satisfy the recurrence. -/
theorem prefix_expansion {b : ℕ → ℕ} (hb : FollowsRule b) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ v, PrefixOf n v b →
      |(n:ℝ)^2/2 - b n - seriesPart n - n*tableCorrection n v| ≤
        K * ((n:ℝ) * speed n) := by
  obtain ⟨K,hK⟩ := (rate_of_rule hb).bound
  refine ⟨K,?_⟩
  have hl := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop 3,hK,hl.eventually (eventually_ge_atTop 0)] with n hn he hh
  intro v hv
  have hp : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hs : 0 ≤ speed n := Real.rpow_nonneg (div_nonneg hh hp) _
  rw [table_correct hb hn hv]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs)] using he

end
end Quet
