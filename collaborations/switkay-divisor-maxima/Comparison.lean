import Mathlib

/-! Comparison of logarithmic slopes for Switkay's question. -/
open Real Set
noncomputable section
namespace Switkay

def g (s y : ℝ) := s / (exp (s / y) - 1)
def gp (s y : ℝ) := (s / y)^2 * exp (s / y) / (exp (s / y) - 1)^2
def bracket (u : ℝ) := (u - 2) * exp u + u + 2

lemma bracket_pos {u : ℝ} (hu : 0 ≤ u) : 0 ≤ bracket u := by
  have h (t : ℝ) : HasDerivAt bracket ((t - 1) * exp t + 1) t := by
    unfold bracket
    convert! (((((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
      (hasDerivAt_id' t)).add_const 2) using 1
    ring
  have hm : Monotone bracket := by
    apply monotone_of_deriv_nonneg (fun x => (h x).differentiableAt)
    intro t
    rw [(h t).deriv]
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    linarith
  simpa [bracket] using hm hu

variable {s y : ℝ}

lemma denom (hs : 0 < s) (hy : 0 < y) : 0 < exp (s / y) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hs hy))

set_option maxHeartbeats 800000 in
lemma dg (hs : 0 < s) (hy : 0 < y) : HasDerivAt (g s) (gp s y) y := by
  have h := ((hasDerivAt_const y s).div (hasDerivAt_id' y) hy.ne').exp
  unfold g gp
  convert! (hasDerivAt_const y s).div (h.sub_const 1) (denom hs hy).ne' using 1
  simp only [Pi.div_apply]
  field_simp
  ring

set_option maxHeartbeats 1500000 in
lemma dgp (hs : 0 < s) (hy : 0 < y) : HasDerivAt (gp s)
    ((s / y)^3 * exp (s / y) * bracket (s / y) / (s * (exp (s / y) - 1)^3)) y := by
  have h := (hasDerivAt_const y s).div (hasDerivAt_id' y) hy.ne'
  have he := denom hs hy
  unfold gp bracket
  convert! ((h.pow 2).mul h.exp).div ((h.exp.sub_const 1).pow 2)
    (pow_ne_zero 2 he.ne') using 1
  simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring_nf
  rw [show s^2 * y^2 * y⁻¹ = s^2 * y by field_simp]

theorem shape (hs : 0 < s) : MonotoneOn (g s) (Ioi 0) ∧ ConvexOn ℝ (Ioi 0) (g s) := by
  have hc : ContinuousOn (g s) (Ioi 0) := fun _ h => (dg hs h).continuousAt.continuousWithinAt
  constructor
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := gp s) (convex_Ioi 0) hc
    · exact fun _ h => (dg hs (interior_subset h)).hasDerivWithinAt
    · intro x _
      unfold gp
      positivity
  · apply convexOn_of_hasDerivWithinAt2_nonneg (f' := gp s)
      (f'' := fun x => (s / x)^3 * exp (s / x) * bracket (s / x) /
        (s * (exp (s / x) - 1)^3)) (convex_Ioi 0) hc
    · exact fun _ h => (dg hs (interior_subset h)).hasDerivWithinAt
    · exact fun _ h => (dgp hs (interior_subset h)).hasDerivWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      have := bracket_pos (div_pos hs hx').le
      have := denom hs hx'
      positivity

def F (s x : ℝ) := log (1 - exp (-(s*x)))

lemma dF (hs : 0 < s) (hy : 0 < y) : HasDerivAt (F s) (g s y⁻¹) y := by
  have he : 1 - exp (-(s*y)) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hs hy)))).ne'
  have h := ((hasDerivAt_id' y).const_mul s).neg.exp
  unfold F g
  convert! ((h.const_sub 1).log he) using 1
  simp only [Pi.neg_apply]
  rw [Real.exp_neg, div_inv_eq_mul]
  have : 1 < exp (s*y) := Real.one_lt_exp_iff.mpr (mul_pos hs hy)
  field_simp

lemma chord {G : ℝ → ℝ} (hg : MonotoneOn G (Ioi 0)) (h : ConvexOn ℝ (Ioi 0) G)
    {l r : ℝ} (hl : 0 < l) (hlr : l < r) :
    ∃ m b : ℝ, 0 ≤ m ∧ (∀ x, 0 < x → x < l ∨ r < x → m*x+b ≤ G x) ∧
      (∀ x, l < x → x < r → G x ≤ m*x+b) := by
  have hr := hl.trans hlr
  let m := (G r - G l) / (r-l)
  have eq : m*(r-l) = G r - G l := div_mul_cancel₀ _ (sub_pos.mpr hlr).ne'
  refine ⟨m, G l - m*l, div_nonneg (sub_nonneg.mpr (hg hl hr hlr.le))
    (sub_nonneg.mpr hlr.le), ?_, ?_⟩
  · rintro x hx (hxl|hrx)
    · have a : G l - G x ≤ m*(l-x) :=
        (div_le_iff₀ (sub_pos.mpr hxl)).mp (h.slope_mono_adjacent hx hr hxl hlr)
      linarith
    · have a : m*(x-r) ≤ G x - G r :=
        (le_div_iff₀ (sub_pos.mpr hrx)).mp (h.slope_mono_adjacent hl hx hlr hrx)
      linarith
  · intro x hxl hxr
    have a : G x - G l ≤ m*(x-l) :=
      (div_le_iff₀ (sub_pos.mpr hxl)).mp
        (h.secant_mono hl (hl.trans hxl) hr hxl.ne' hlr.ne' hxr.le)
    linarith

lemma incr {a b : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hab : a < b)
    (hc : ∀ x, 0 < x → DifferentiableAt ℝ f x)
    (hd : ∀ x, a < x → x < b → 0 ≤ deriv f x) : f a ≤ f b := by
  have m : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hc x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
    · exact fun x hx => (hc x (ha.trans_le (interior_subset hx).1)).differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => hd x hx.1 hx.2
  exact m (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le

set_option maxHeartbeats 1200000 in
/-- The endpoint comparison for the two logarithmic increments. -/
theorem compare_slopes {a b c d : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hab : a < b) (hac : a < c) (hcd : c < d)
    (h0 : (log d - log c)/(d-c) ≤ (log b - log a)/(b-a)) :
    (F s d - F s c)/(d-c) ≤ (F s b - F s a)/(b-a) := by
  have hb := ha.trans hab
  have hc := ha.trans hac
  have hd := hc.trans hcd
  obtain ⟨mono, cv⟩ := shape hs
  rcases le_or_gt b d with hbd|hdb
  · have hanti : AntitoneOn (deriv (F s)) (interior (Ioi 0)) := by
      rw [interior_Ioi]
      intro x hx y hy hxy
      rw [(dF hs hy).deriv, (dF hs hx).deriv]
      change 0 < x at hx
      change 0 < y at hy
      exact mono (show 0 < y⁻¹ from inv_pos.mpr hy) (show 0 < x⁻¹ from inv_pos.mpr hx) ((inv_le_inv₀ hy hx).mpr hxy)
    have hconc : ConcaveOn ℝ (Ioi 0) (F s) := hanti.concaveOn_of_deriv (convex_Ioi 0)
      (fun _ h => (dF hs h).continuousAt.continuousWithinAt)
      (fun _ h => (dF hs (interior_subset h)).differentiableAt.differentiableWithinAt)
    have had := hac.trans hcd
    have h1 := hconc.neg.secant_mono hd ha hc had.ne hcd.ne hac.le
    have h2 := hconc.neg.secant_mono ha hb hd hab.ne' had.ne' hbd
    simp only [Pi.neg_apply] at h1 h2
    rw [div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr had)] at h2
    have h3 : (F s d - F s c)/(d-c) ≤ (F s d - F s a)/(d-a) := by
      rw [← neg_div_neg_eq, ← neg_div_neg_eq (-(F s c) - -(F s d)), div_le_div_iff₀ (by linarith) (by linarith)] at h1
      rw [div_le_div_iff₀ (sub_pos.mpr hcd) (sub_pos.mpr had)]
      linarith
    apply h3.trans
    rw [div_le_div_iff₀ (sub_pos.mpr had) (sub_pos.mpr hab)]
    linarith
  · obtain ⟨m,k,hm,hout,hin⟩ := chord mono cv (inv_pos.mpr hd)
      ((inv_lt_inv₀ hd hc).mpr hcd)
    let R := fun x => F s x - m*log x - k*x
    have dr (x : ℝ) (hx : 0 < x) :
        HasDerivAt R (g s x⁻¹ - m*x⁻¹ - k*1) x :=
      ((dF hs hx).sub ((Real.hasDerivAt_log hx.ne').const_mul m)).sub
        ((hasDerivAt_id' x).const_mul k)
    have diff (x : ℝ) (hx : 0 < x) := (dr x hx).differentiableAt
    have h1 : R a ≤ R c := by
      apply incr ha hac diff
      intro x hx hxc
      have hp := ha.trans hx
      rw [(dr x hp).deriv]
      linarith [hout _ (inv_pos.mpr hp) (.inr ((inv_lt_inv₀ hc hp).mpr hxc))]
    have h2 : R d ≤ R b := by
      apply incr hd hdb diff
      intro x hx _
      have hp := hd.trans hx
      rw [(dr x hp).deriv]
      linarith [hout _ (inv_pos.mpr hp) (.inl ((inv_lt_inv₀ hp hd).mpr hx))]
    have h3 : -R c ≤ -R d := by
      apply incr (f := fun t => -R t) hc hcd (fun t ht => (diff t ht).neg)
      intro x hx hxd
      have hp := hc.trans hx
      change 0 ≤ deriv (-R) x
      rw [(dr x hp).neg.deriv]
      linarith [hin _ ((inv_lt_inv₀ hd hp).mpr hxd) ((inv_lt_inv₀ hp hc).mpr hx)]
    have h4 := mul_le_mul_of_nonneg_right (show R d - R c ≤ R b - R a by linarith)
      (sub_pos.mpr hcd).le
    have h5 := mul_le_mul_of_nonpos_left (show d-c ≤ b-a by linarith)
      (show R d - R c ≤ 0 by linarith)
    rw [div_le_div_iff₀ (sub_pos.mpr hcd) (sub_pos.mpr hab)] at h0 ⊢
    unfold R at h4 h5
    linarith only [h4, h5, mul_le_mul_of_nonneg_left h0 hm]


/-- Bertrand's prime separates the first omitted power of two for n = a - 1 ≥ 6. -/
theorem tail (n : ℕ) (h : 6 ≤ n) :
    (∃ p : ℕ, p.Prime ∧ 2^n < p ∧ p ≤ 2^(n+1)) ∧
    (2 : ℝ) < (1 + 1/((n : ℝ)+2))^n := by
  constructor
  · simpa only [pow_succ'] using Nat.exists_prime_lt_and_le_two_mul (2^n) (by positivity)
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    push_cast
    have hden : (1:ℝ) ≤ (n+3 : ℝ)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hneg : (-2:ℝ) ≤ -(1 / (n+3 : ℝ)^2) := by
      have h1 := one_div_le_one_div_of_le zero_lt_one hden
      linarith
    have factor : (1 + 1/((n:ℝ)+2)) * (1 + -(1/((n:ℝ)+3)^2)) =
        1 + 1/((n:ℝ)+1+2) := by field_simp; ring
    have growth : (1:ℝ) ≤ (1 + (n:ℝ) * -(1/((n:ℝ)+3)^2)) * (1 + 1/((n:ℝ)+1+2)) := by
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hg := growth.trans (mul_le_mul_of_nonneg_right (one_add_mul_le_pow hneg n) (by positivity))
    apply ih.trans_le
    conv => rhs; rw [pow_succ, ← factor, mul_pow, mul_assoc, factor]
    exact le_mul_of_one_le_right (by positivity) hg

/-- A row gives the LCM, the first prime beyond m, and a rational exponent r/t.
For each prime up to that next prime, search for a boundary power. -/
def accepts (m N P r t : ℕ) : Bool :=
  decide (0 < r ∧ 0 < t ∧ m < P ∧ P.Prime) &&
  ((List.range m).map (· + 1)).foldl Nat.lcm 1 == N &&
  (List.range (P+1)).all fun p => !decide p.Prime ||
    (List.range 5).any fun j =>
      decide (p^j ≤ m ∧ m < p^(j+1) ∧
        (j = 0 ∨ j^t * p^r < (j+1)^t) ∧ (j+2)^t < (j+1)^t * p^r)

/-- One pair of prime powers excludes every m in the interval [lo,hi]. -/
def rejects (lo hi p q j r t : ℕ) : Bool :=
  decide (p.Prime ∧ q.Prime ∧ 0 < j ∧ 0 < r ∧ 0 < t ∧ p ≤ lo ∧ lo ≤ hi ∧
    hi < q^j ∧ 2^t < p^r ∧ j^t * q^r < (j+1)^t)

set_option maxHeartbeats 1000000 in
theorem positive_rows :
    accepts 2 2 3 2 3 ∧ accepts 3 6 5 3 5 ∧ accepts 4 12 5 1 2 ∧
    accepts 5 60 7 3 7 ∧ accepts 6 60 7 3 7 ∧ accepts 9 2520 11 1 3 ∧
    accepts 10 2520 11 1 3 ∧ accepts 16 720720 17 4 15 := by decide +kernel

theorem negative_rows :
    rejects 7 7 7 2 3 2 5 ∧ rejects 8 8 7 3 2 4 11 ∧ rejects 11 15 11 2 4 3 10 ∧
    rejects 17 31 17 2 5 1 4 ∧ rejects 32 63 31 2 6 2 9 ∧ rejects 64 127 61 2 7 2 11 := by
  decide +kernel

/-- At k = -10 the bounds from comparing 120 to 60 and to 840 are incompatible. -/
theorem gap120 :
    log (1 + 1 / (2^10 + 4^10 + 8^10)) / log 2 < log (1 + 1 / 7^10) / log 7 := by
  let x : ℝ := 1 + 1 / (2^10 + 4^10 + 8^10)
  have hx : 1 < x := by unfold x; norm_num
  have xp := zero_lt_one.trans hx
  have hl : log 7 < 3 * log 2 := by
    have hh := Real.log_lt_log (by norm_num : (0:ℝ) < 7) (by norm_num : (7:ℝ) < 2^3)
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  have hr : 3 * log x < log (1 + 1 / 7^10) := by
    have hh := Real.log_lt_log (by positivity : 0 < x^3)
      (by unfold x; norm_num : x^3 < (1:ℝ) + 1 / 7^10)
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_div_iff₀ h2 (Real.log_pos (by norm_num))]
  change log x * log 7 < _
  calc
    _ < log x * (3 * log 2) := mul_lt_mul_of_pos_left hl (Real.log_pos hx)
    _ = 3 * log x * log 2 := by ring
    _ < _ := mul_lt_mul_of_pos_right hr h2

#print axioms gap120
#print axioms positive_rows
#print axioms negative_rows
#print axioms compare_slopes
#print axioms tail
end Switkay
