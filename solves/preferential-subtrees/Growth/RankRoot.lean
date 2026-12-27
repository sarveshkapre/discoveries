import Growth.RankSum

/-!
# Existence and uniqueness of the equal-rank threshold

The endpoint comparison costs one harmonic series. Above the endpoint
the infinite sum is continuous, strictly decreasing, and already less
than one at population rate divided by the number of hosts.
-/

open Real Finset Filter
open scoped Topology
noncomputable section
namespace PA.BirthRate
variable (f : BirthRate) {k : ℕ} {s : ℝ}

private theorem ratio {r : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (e : k*s = f.b) :
    r / (r+f.b) ≤ ((r+f.b)/(r+f.b+s))^k := by
  have := f.slope
  have lo : -1 ≤ -s/(r+f.b+s) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h := one_add_mul_le_pow (by linarith : -2 ≤ -s/(r+f.b+s)) k
  rw [show 1 + -s/(r+f.b+s) = (r+f.b)/(r+f.b+s) by field_simp; ring] at h
  refine le_trans ?_ h
  rw [← mul_div_assoc, mul_neg, e, neg_div]
  have mono := div_le_div_of_nonneg_left f.slope (show 0 < r+f.b by positivity)
    (le_add_of_nonneg_right hs)
  linarith only [mono, show r/(r+f.b) + f.b/(r+f.b) = 1 by
    rw [← add_div, div_self (by positivity)]]

theorem harmonic (hs : 0 ≤ s) (e : k*s = f.b) (n : ℕ) :
    f.birth s 1^k * f.a / f.rate n ≤ f.birth s (n+1)^k := by
  induction n with
  | zero =>
    rw [show f.rate 0 = f.a by simp [rate], mul_div_cancel_right₀ _ f.first.ne']
  | succ n ih =>
    have hp := f.rate_pos n
    have bp := f.slope
    have step : f.rate (n+1) = f.rate n + f.b := by simp [rate]; ring
    conv_rhs => rw [birth, mul_pow]
    rw [step]
    have a := f.first
    have b := f.birth_positive hs 1
    rw [show f.birth s 1^k * f.a / (f.rate n + f.b) =
      f.birth s 1^k * f.a / f.rate n * (f.rate n / (f.rate n + f.b)) by field_simp]
    exact mul_le_mul ih (f.ratio hp hs e) (by positivity)
      (pow_nonneg (f.birth_positive hs _).le _)

private theorem above_one (hs : 0 ≤ s) (e : k*s = f.b) :
    ∃ n, 1 < ∑ i ∈ range n, f.birth s (i+1)^k := by
  let c := f.birth s 1^k * f.a / (f.a + f.b)
  have a := f.first
  have b := f.slope
  have u := f.birth_positive hs 1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n, hn⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (1/c))).exists
  refine ⟨n, lt_of_lt_of_le ((div_lt_iff₀ hc).mp hn) ?_⟩
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  apply le_trans _ (f.harmonic hs e i)
  have hi := f.rate_pos i
  rw [mul_comm, one_div, ← div_eq_mul_inv]
  unfold c
  rw [div_div]
  exact div_le_div_of_nonneg_left (by positivity) hi (by
    unfold rate
    nlinarith [show 0 ≤ f.a * i by positivity])

/-- The scalar reference rate exists for every nonnegative slope. -/
theorem canonical_root (hk : 2 ≤ k) :
    ∃! s : ℝ, f.b < k*s ∧ k*s < f.alpha ∧ f.canonical k s = 1 := by
  let x := f.b / k
  let y := f.alpha / k
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have bx : k*x = f.b := mul_div_cancel₀ _ kp.ne'
  have by' : k*y = f.alpha := mul_div_cancel₀ _ kp.ne'
  have ba : f.b < f.alpha := lt_add_of_pos_left _ f.first
  have xp : 0 ≤ x := div_nonneg f.slope kp.le
  have xy : x < y := div_lt_div_of_pos_right ba kp
  obtain ⟨n, hn⟩ := f.above_one xp bx
  let g := fun u => ∑ i ∈ range n, f.birth u (i+1)^k
  have cg : ContinuousOn g (Set.Ici 0) :=
    continuousOn_finsetSum _ (fun i _ => (f.birth_cont _).pow _)
  have ct : ContinuousWithinAt g (Set.Ioi x) x :=
    (cg x xp).mono (fun _ h => xp.trans (le_of_lt h))
  have ax : ∀ᶠ u in 𝓝[>] x, x < u := self_mem_nhdsWithin
  have ay : ∀ᶠ u in 𝓝[>] x, u < y := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds xy)
  have gt : ∀ᶠ u in 𝓝[>] x, 1 < g u := ct.eventually (lt_mem_nhds hn)
  obtain ⟨u, hu, h₁, h₂⟩ := (gt.and (ax.and ay)).exists
  have xu : x < u := h₁
  have uy : u < y := h₂
  have bu : f.b < k*u := bx ▸ mul_lt_mul_of_pos_left xu kp
  have lo : 1 < f.canonical k u :=
    lt_of_lt_of_le hu ((f.canonical_sum hk bu).sum_le_tsum _ (fun i _ =>
      pow_nonneg (f.birth_positive (xp.trans xu.le) _).le _))
  have hi : f.canonical k y < 1 := by
    have h := f.canonical_lt hk (show f.b < k*y by rwa [by'])
    rwa [by', f.price_alpha] at h
  obtain ⟨s, ⟨us, sy⟩, he⟩ := intermediate_value_Icc' uy.le
    ((f.canonical_cont hk bu).mono Set.Icc_subset_Ici_self) ⟨hi.le, lo.le⟩
  have bs := bu.trans_le (mul_le_mul_of_nonneg_left us kp.le)
  have lt : s < y := sy.lt_of_ne (fun e => by rw [e] at he; exact hi.ne he)
  refine ⟨s, ⟨bs, (mul_lt_mul_of_pos_left lt kp).trans_eq by', he⟩, ?_⟩
  rintro t ⟨bt, _, ht⟩
  rcases lt_trichotomy t s with l | e | l
  · exact ((f.canonical_strict hk bt l).ne (he.trans ht.symm)).elim
  · exact e
  · exact ((f.canonical_strict hk bs l).ne (ht.trans he.symm)).elim

end PA.BirthRate
