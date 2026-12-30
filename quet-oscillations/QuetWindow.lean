module

public import QuetBudget

@[expose] public section

/-!
# The loss of one or two powers

At fixed h the coordinate X increases by (log 2)/2^(h+1) when the
integer input doubles. The band with budget h+1 already covers a
growing interval of X. This gives all real subsequential limits for
the error with one fewer power, even on powers of two.
-/

namespace Quet.Cut
open Filter Topology Real
noncomputable section

/-- Error of the approximation minus the true term, without a parity sign. -/
def residual (b : ℕ → ℕ) (n h : ℕ) : ℝ :=
  ((n:ℝ)^2/2 - b n - approx h n - n*oscillation (start n)) / n

lemma after_eq (b : ℕ → ℕ) (n h : ℕ) :
    after b n h = (-1:ℝ)^h * residual b n h := rfl

lemma abs_after (b : ℕ → ℕ) (n h : ℕ) :
    |after b n h| = |residual b n h| := by
  simp [after_eq,abs_mul]

lemma lower_edge (h : ℕ) (hh : 1 ≤ h) :
    X (ceiling h) h < -(h:ℝ) * log 2 := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have he : X (ceiling h) h = -3/2 * h * log 2 := by
    rw [X,bias,ceiling,log_power,one_div,inv_pow,pow_succ _ h]
    push_cast
    field_simp
    ring
  rw [he]
  linarith only [mul_pos hp hl]

lemma upper_edge (h : ℕ) : (h:ℝ)*log 2 ≤ X (ceiling (h+1)) h := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he : X (ceiling (h+1)) h = ((h:ℝ)^2+h+2)/2 * log 2 := by
    rw [X,bias,ceiling,log_power,one_div,inv_pow]
    push_cast
    field_simp
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((h:ℝ)-1/2)]) hl.le

lemma X_mono (h : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : X a h ≤ X b h := by
  have hl := Real.log_le_log (show (0:ℝ) < a by exact_mod_cast ha)
    (show (a:ℝ) ≤ b by exact_mod_cast hab)
  exact sub_le_sub (mul_le_mul_of_nonneg_right hl (by positivity)) le_rfl

def mesh (h : ℕ) : ℝ := log 2 * (1/2:ℝ)^(h+1)

lemma mesh_limit : Tendsto mesh atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).comp (tendsto_add_atTop_nat 1)
  unfold mesh
  simpa only [mul_zero,Function.comp_def] using h.const_mul (log 2)

lemma mesh_step (k h : ℕ) : X (2^(k+1)) h = X (2^k) h + mesh h := by
  rw [X,X,log_power,log_power,mesh]
  push_cast
  ring

theorem locate (h : ℕ) (hh : 1 ≤ h) {v : ℝ}
    (hl : -(h:ℝ)*log 2 ≤ v) (hu : v ≤ (h:ℝ)*log 2) :
    ∃ k : ℕ, budget (2^k) = h+1 ∧ v ≤ X (2^k) h ∧ X (2^k) h ≤ v + mesh h := by
  classical
  have hx : ∃ k : ℕ, v ≤ X (2^k) h :=
    ⟨(h+1)^2 * 2^(h+1),hu.trans (upper_edge h)⟩
  let k := Nat.find hx
  have hk : v ≤ X (2^k) h := Nat.find_spec hx
  have hlo : ceiling h < 2^k := by
    by_contra! hle
    exact ((lower_edge h hh).trans_le hl).not_ge
      (hk.trans (X_mono h (by positivity) hle))
  have hhi : 2^k ≤ ceiling (h+1) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    exact Nat.find_min' hx (hu.trans (upper_edge h))
  refine ⟨k,le_antisymm (budget_le_iff.mpr hhi)
    (Nat.succ_le_of_lt (lt_of_not_ge fun he => hlo.not_ge (budget_le_iff.mp he))),hk,?_⟩
  have hk0 : k ≠ 0 := by
    intro he
    rw [he,pow_zero] at hlo
    exact hlo.not_ge (show 1 ≤ ceiling h by exact Nat.one_le_two_pow)
  have hf : X (2^(k-1)) h < v := lt_of_not_ge (Nat.find_min hx (show k-1 < k by omega))
  have he := mesh_step (k-1) h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at he
  rw [he]
  exact add_le_add hf.le le_rfl

lemma skipped_pair (n : ℕ) (hn : 2 ≤ budget n) :
    ((budget n - 2:ℕ):ℝ) * log 2 ≤ X n (budget n - 2) := by
  let h := budget n - 2
  have hs : ceiling (h+1) < n := by
    apply lt_of_not_ge
    intro hle
    have : budget n ≤ h+1 := budget_le_iff.mpr hle
    dsimp [h] at this
    omega
  exact (upper_edge h).trans (X_mono h (by unfold ceiling; positivity) hs.le)

/-- Even after the oscillatory correction, deleting two powers leaves an
error whose absolute value divided by n tends to infinity. -/
theorem two_fewer {b : ℕ → ℕ} (hb : FollowsRule b) :
    Tendsto (fun n => |residual b n (budget n - 2)|) atTop atTop := by
  let r (n : ℕ) := budget n - 2
  have hr : Tendsto r atTop atTop := (tendsto_sub_atTop_nat 2).comp budget_tends
  have hf : Tendsto (fun n => (r n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  have hx : Tendsto (fun n => X n (r n)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _
      (hf.atTop_mul_const (Real.log_pos (show (1:ℝ) < 2 by norm_num)))
    filter_upwards [budget_tends.eventually (eventually_ge_atTop 2)] with n hn
    exact skipped_pair n hn
  have hN : Tendsto (fun i : ℕ => i) atTop atTop := tendsto_id
  have ha := (comparison hb hN r).add_atTop ((uniform_limit hN hr).pos_mul_atTop
    amplitude_pos (Real.tendsto_exp_atTop.comp hx))
  apply tendsto_atTop_mono _ ha
  intro n
  change after b n (r n) - relative n (r n)*exp (X n (r n)) +
      relative n (r n)*exp (X n (r n)) ≤ |residual b n (r n)|
  rw [sub_add_cancel,← abs_after]
  exact le_abs_self _

lemma height : Tendsto (fun h : ℕ => (h:ℝ)*log 2) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))

/-- In every sufficiently late band choose a power of two whose signed
error tends to the prescribed nonnegative limit. -/
theorem tune {b : ℕ → ℕ} (hb : FollowsRule b) (z : ℝ) (hz : 0 ≤ z) :
    ∃ k : ℕ → ℕ, (∀ᶠ h : ℕ in atTop, budget (2^(k h)) = h+1) ∧
      Tendsto (fun h => after b (2^(k h)) h) atTop (𝓝 z) := by
  classical
  let t (h : ℕ) : ℝ := if z = 0 then -(h:ℝ)*log 2 else log (z / amplitude)
  have ht : ∀ᶠ h : ℕ in atTop, -(h:ℝ)*log 2 ≤ t h ∧ t h ≤ (h:ℝ)*log 2 := by
    filter_upwards [height.eventually (eventually_ge_atTop |log (z/amplitude)|)] with h hh
    have hp := (abs_nonneg _).trans hh
    dsimp [t]
    split
    · exact ⟨le_rfl,by linarith only [hp]⟩
    · rw [neg_mul]
      exact abs_le.mp hh
  have hh : ∀ h : ℕ, ∃ k : ℕ, (1 ≤ h ∧ -(h:ℝ)*log 2 ≤ t h ∧ t h ≤ (h:ℝ)*log 2) →
      budget (2^k) = h+1 ∧ t h ≤ X (2^k) h ∧ X (2^k) h ≤ t h + mesh h := by
    intro h
    by_cases h1 : 1 ≤ h ∧ -(h:ℝ)*log 2 ≤ t h ∧ t h ≤ (h:ℝ)*log 2
    · obtain ⟨k,hk⟩ := locate h h1.1 h1.2.1 h1.2.2
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h2 => False.elim (h1 h2)⟩
  choose k hk using hh
  have hs : ∀ᶠ h : ℕ in atTop, budget (2^(k h)) = h+1 ∧ t h ≤ X (2^(k h)) h ∧
      X (2^(k h)) h ≤ t h + mesh h := by
    filter_upwards [eventually_ge_atTop 1,ht] with h h1 h2
    exact hk h ⟨h1,h2⟩
  have hn : Tendsto (fun h => 2^(k h) : ℕ → ℕ) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [hs] with h h1
    have hu : ceiling h < 2^(k h) := by
      by_contra! hle
      have hv : budget (2^(k h)) ≤ h := budget_le_iff.mpr hle
      rw [h1.1] at hv
      omega
    exact (self_le h).trans hu.le
  refine ⟨k,hs.mono (fun _ h => h.1),?_⟩
  have hi : Tendsto (fun j : ℕ => j) atTop atTop := tendsto_id
  by_cases hz0 : z = 0
  · rw [hz0]
    apply (criterion hb hn hi).mpr
    have hc : Tendsto t atTop atBot := by
      apply tendsto_atBot.2
      intro a
      filter_upwards [height.eventually (eventually_ge_atTop (-a))] with h hh
      simp only [t,ite_eq_left hz0,neg_mul]
      linarith only [hh]
    apply tendsto_atBot_mono' atTop _ (hc.atBot_add mesh_limit)
    exact hs.mono (fun _ H => H.2.2)
  · have hc : Tendsto t atTop (𝓝 (log (z/amplitude))) := by
      unfold t
      simp only [ite_eq_right hz0]
      exact tendsto_const_nhds
    have hx : Tendsto (fun h => X (2^(k h)) h) atTop (𝓝 (log (z/amplitude))) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hc
        (by simpa only [add_zero] using hc.add mesh_limit)
        (hs.mono (fun _ H => H.2.1)) (hs.mono (fun _ H => H.2.2))
    have hu := transition hb hn hi hx
    rw [exp_log (div_pos (lt_of_le_of_ne hz (Ne.symm hz0)) amplitude_pos),
        mul_div_cancel₀ _ amplitude_pos.ne'] at hu
    exact hu

/-- Removing the last power can leave *any* prescribed real multiple of
n in the limit. Even the exponents of the chosen inputs strictly increase. -/
theorem one_fewer {b : ℕ → ℕ} (hb : FollowsRule b) (z : ℝ) :
    ∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun i => residual b (2^(l i)) (budget (2^(l i)) - 1)) atTop (𝓝 z) := by
  obtain ⟨k,hk,hz⟩ := tune hb |z| (abs_nonneg z)
  obtain ⟨a,ha⟩ := hk.exists_forall_of_atTop
  let d := if z < 0 then 1 else 0
  let r (i : ℕ) := 2*(a+i)+d
  have hr : StrictMono r := by
    intro i j hij
    dsimp [r]
    omega
  have hu (i : ℕ) : budget (2^(k (r i))) = r i+1 := ha (r i) (by dsimp [r]; omega)
  have hs (i : ℕ) : (-1:ℝ)^(r i) = (-1:ℝ)^d := by
    rw [show r i = 2*(a+i)+d by rfl,pow_add,pow_mul]
    norm_num
  have hc : (-1:ℝ)^d * |z| = z := by
    dsimp [d]
    split
    · rename_i h
      simp [abs_of_neg h]
    · rename_i h
      simp [abs_of_nonneg (le_of_not_gt h)]
  refine ⟨fun i => k (r i),?_,?_⟩
  · intro i j hij
    by_contra! hle
    have hv : budget (2^(k (r j))) ≤ budget (2^(k (r i))) :=
      budget_le_iff.mpr ((Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans (budget_spec _))
    rw [hu,hu] at hv
    exact (hr hij).not_ge (Nat.succ_le_succ_iff.mp hv)
  · have hf := (hz.comp hr.tendsto_atTop).const_mul ((-1:ℝ)^d)
    rw [hc] at hf
    apply hf.congr'
    filter_upwards with i
    change (-1:ℝ)^d * after b (2^(k (r i))) (r i) =
      residual b (2^(k (r i))) (budget (2^(k (r i)))-1)
    rw [hu,Nat.add_sub_cancel,after_eq,hs,← mul_assoc,← sq,← pow_mul,
      mul_comm d 2,pow_mul]
    norm_num

end
end Quet.Cut
