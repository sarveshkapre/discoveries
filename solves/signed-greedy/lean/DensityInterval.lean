import StageBand

open Filter
namespace SignedGreedy.Six

variable {a : ℕ → ℤ}

/-- The density through an integer cutoff. -/
noncomputable def density (a : ℕ → ℤ) (x : ℕ) : ℝ := (countTo a x : ℝ) / (x:ℝ)

private theorem threshold (ε : ℝ) (he : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ x ≥ bottom j, (500:ℝ)+158*j < ε*x := by
  obtain ⟨N,hn⟩ := exists_nat_gt (700/ε)
  refine ⟨N+1, ?_⟩
  intro j hj x hx
  have hjr : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hN : (N:ℝ) < j := by exact_mod_cast (show N < j by omega)
  have hi := (div_lt_iff₀ he).mp (lt_trans hn hN)
  have hb : (j:ℝ)^2 ≤ (x:ℝ) := by
    have b := bottom_size j
    exact_mod_cast (show (j:ℤ)^2 ≤ (x:ℤ) by omega)
  have hh := mul_lt_mul_of_pos_right hi (show 0 < (j:ℝ) by linarith)
  have hb' := mul_le_mul_of_nonneg_left hb he.le
  linarith

private theorem within_band (g : Greedy rule a) {j x : ℕ} (lo : bottom j ≤ x)
    (hi : x < bottom (j+1)) {ε : ℝ} (he : 0 < ε)
    (hx : (500:ℝ)+158*j < ε*x) :
    (3:ℝ)/8 ≤ density a x ∧ density a x < 15/32+ε := by
  obtain ⟨low,up⟩ := full_band g lo hi
  have low' : (3:ℝ)*x ≤ 8*countTo a x := by exact_mod_cast low
  have up' : (32:ℝ)*countTo a x ≤ 15*x+500+158*j := by exact_mod_cast up
  have b := bottom_size j
  have := sq_nonneg (j:ℤ)
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  unfold density
  rw [le_div_iff₀ xp, div_lt_iff₀ xp]
  have := mul_pos he xp
  constructor <;> linarith

theorem bottom_ge_succ (j : ℕ) : j+1 ≤ bottom j := by
  have := bottom_size j
  have h : (j:ℤ) ≤ (j:ℤ)^2 := by nlinarith
  omega

theorem eventual_band (g : Greedy rule a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, (3:ℝ)/8 ≤ density a x ∧ density a x < 15/32+ε := by
  obtain ⟨J,hJ⟩ := threshold ε he
  refine eventually_atTop.2 ⟨bottom J, ?_⟩
  intro x hx
  have hu : ∃ j : ℕ, x < bottom (j+1) := by
    refine ⟨x, ?_⟩
    have := bottom_ge_succ (x+1)
    omega
  let j := Nat.find hu
  have hi : x < bottom (j+1) := Nat.find_spec hu
  have inc : StrictMono bottom := strictMono_nat_of_lt_succ
    (fun k => (endpoints k).1.trans (endpoints k).2)
  have hj : J ≤ j := by
    by_contra! h
    exact (not_lt_of_ge hx) (hi.trans_le (inc.monotone h))
  have lo : bottom j ≤ x := by
    by_cases h : j = 0
    · have e : j=J := by omega
      rwa [e]
    have h' : ¬ x < bottom (j-1+1) := Nat.find_min hu (show j-1 < j by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h'
    exact not_lt.mp h'
  exact within_band g lo hi he (hJ j hj x lo)

/-- Each sufficiently late stage visits every level in the interval
to any prescribed accuracy. Only one new choice can appear per integer. -/
theorem stage_crossing (g : Greedy rule a) {u ε : ℝ}
    (hl : 3/8 ≤ u) (hu : u ≤ 15/32) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∃ x : ℕ, bottom j ≤ x ∧ x ≤ crest j ∧
      dist (density a x) u < ε := by
  classical
  obtain ⟨J,hJ⟩ := threshold ε he
  refine eventually_atTop.2 ⟨J, ?_⟩
  intro j hj
  have valid : bottom j ≤ crest j ∧ u*crest j ≤ countTo a (crest j) := by
    have hi := crest_count g j (crest j) le_rfl (endpoints j).2
    have hh : (32:ℝ)*countTo a (crest j) = 15*crest j+192+158*j := by
      exact_mod_cast hi
    refine ⟨(endpoints j).1.le,?_⟩
    have ht := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (crest j))
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hp : ∃ n : ℕ, bottom j ≤ n ∧ u*n ≤ countTo a n := ⟨_, valid⟩
  let x := Nat.find hp
  obtain ⟨lo,lb⟩ : bottom j ≤ x ∧ u*x ≤ countTo a x := Nat.find_spec hp
  have hi : x ≤ crest j := Nat.find_min' hp valid
  have pos : 0 < x := by have := bottom_ge_succ j; omega
  have xp : (0:ℝ) < x := by exact_mod_cast pos
  have tol := hJ j hj x lo
  have lb' : u ≤ density a x := (le_div_iff₀ xp).mpr lb
  refine ⟨x,lo,hi,?_⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lb'),sub_lt_iff_lt_add]
  unfold density
  rw [div_lt_iff₀ xp]
  by_cases h : bottom j = x
  · have cl : (8:ℝ)*countTo a (bottom j) = 3*bottom j+204+38*j := by
      exact_mod_cast (bottom_count g j)
    rw [h] at cl
    have := mul_le_mul_of_nonneg_right hl xp.le
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have prev : ¬(bottom j ≤ x-1 ∧ u*((x-1:ℕ):ℝ) ≤ countTo a (x-1)) :=
    Nat.find_min hp (show x-1 < x by omega)
  have pr : (countTo a (x-1):ℝ) < u*((x-1:ℕ):ℝ) := lt_of_not_ge (fun h' => prev ⟨by omega,h'⟩)
  rw [Nat.cast_sub pos,Nat.cast_one] at pr
  have step : (countTo a x:ℝ) ≤ countTo a (x-1)+1 := by
    have hh := count_step g (x-1)
    rw [Nat.sub_add_cancel pos] at hh
    exact_mod_cast hh
  linarith [Nat.cast_nonneg (α:=ℝ) j]

/-- Exact set of subsequential limits of the counting ratios. -/
theorem density_interval (g : Greedy rule a) (u : ℝ) :
    MapClusterPt u atTop (density a) ↔ u ∈ Set.Icc ((3:ℝ)/8) (15/32) := by
  constructor
  · intro hu
    constructor
    · by_contra! h
      have hh := hu.frequently (gt_mem_nhds h)
      obtain ⟨x,hx,lo,_⟩ := (hh.and_eventually (eventual_band g (show (0:ℝ) < 1 by norm_num))).exists
      exact not_lt_of_ge lo hx
    · by_contra! h
      have he : 0 < (u-15/32)/2 := by linarith
      have hh := hu.frequently (lt_mem_nhds (show 15/32+(u-15/32)/2 < u by linarith))
      obtain ⟨x,hx,_,hi⟩ := (hh.and_eventually (eventual_band g he)).exists
      exact (not_lt_of_ge hi.le) hx
  · rintro ⟨hl,hu⟩
    apply mapClusterPt_iff_frequently.mpr
    intro S hs
    obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (stage_crossing g hl hu he)
    apply frequently_atTop.mpr
    intro k
    obtain ⟨x,hx,_,inside⟩ := hJ (J+k) (by omega)
    have := bottom_ge_succ (J+k)
    exact ⟨x,by omega,ball (Metric.mem_ball.mpr inside)⟩

theorem density_subsequence (g : Greedy rule a) {u : ℝ} (lo : 3/8 ≤ u) (hi : u ≤ 15/32) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (density a ∘ f) atTop (nhds u) :=
  ((density_interval g u).mpr ⟨lo,hi⟩).tendsto_subseq
end SignedGreedy.Six
