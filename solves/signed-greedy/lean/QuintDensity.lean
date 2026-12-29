import QuintBand

/-! Exact cluster set of the proportions of chosen integers. -/
open Filter
namespace SignedGreedy.Quint
variable {r : ℕ} {a : ℕ → ℤ}

private theorem threshold (r : ℕ) (ε A B : ℝ) (he : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ x ≥ bottom r j, A+B*j < ε*x := by
  obtain ⟨N,hn⟩ := exists_nat_gt ((|A|+|B|)/ε)
  refine ⟨N+1, ?_⟩
  intro j hj x hx
  have hjr : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hN : (N:ℝ) < j := by exact_mod_cast (show N < j by omega)
  have hi := (div_lt_iff₀ he).mp (lt_trans hn hN)
  have hb : (j:ℝ)^2 ≤ (x:ℝ) := by
    have b := bottom_size r j
    exact_mod_cast (show (j:ℤ)^2 ≤ (x:ℤ) by omega)
  have hh := mul_lt_mul_of_pos_right hi (show 0 < (j:ℝ) by linarith)
  have hb' := mul_le_mul_of_nonneg_left hb he.le
  have aa := mul_le_mul_of_nonneg_left hjr (abs_nonneg A)
  have bb := mul_le_mul_of_nonneg_right (le_abs_self B) (Nat.cast_nonneg (α:=ℝ) j)
  linarith [le_abs_self A]

/-- Each late stage comes arbitrarily close to every density in the interval. -/
theorem stage_crossing (g : Greedy (rule (coef r)) a) {u ε : ℝ}
    (hl : 4/7 ≤ u) (hu : u ≤ upper r) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∃ x : ℕ, bottom r j ≤ x ∧ x ≤ crest r j ∧
      dist (density a x) u < ε := by
  classical
  obtain ⟨A,uA⟩ := threshold r ε (lossHigh r+stepHigh r:ℝ) (stepHigh r) he
  obtain ⟨B,uB⟩ := threshold r ε (lossLow r) (stepLow r) he
  obtain ⟨C,uC⟩ := threshold r ε 1 0 he
  refine eventually_atTop.2 ⟨A+B+C, ?_⟩
  intro j hj
  by_cases ok : u*crest r j ≤ countTo a (crest r j)
  swap
  · have rise := (endpoints r j).1.le
    refine ⟨crest r j,rise,le_rfl,?_⟩
    have tol := uA j (by omega) (crest r j) rise
    have pos : 0 < (crest r j:ℝ) := by
      have := bottom_ge_succ r j
      exact_mod_cast (show 0 < crest r j by omega)
    have lt : density a (crest r j) < u := (div_lt_iff₀ pos).mpr (lt_of_not_ge ok)
    have edge := crest_count g j (crest r j) le_rfl (endpoints r j).2
    have hh : (numer r:ℝ)*crest r j-(denom r:ℝ)*countTo a (crest r j) =
        lossHigh r+(stepHigh r:ℝ)*((j:ℝ)+1) := by
      unfold high at edge
      exact_mod_cast edge
    have dp : (0:ℝ)<denom r := lt_of_lt_of_le zero_lt_one (den r)
    have u1 := (le_div_iff₀ dp).mp hu
    have u2 := mul_le_mul_of_nonneg_right u1 pos.le
    have u3 := mul_le_mul_of_nonneg_right (den r) (mul_nonneg he.le pos.le)
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr lt)]
    have : u-ε < density a (crest r j) := by
      apply (lt_div_iff₀ pos).mpr
      apply lt_of_mul_lt_mul_left _ dp.le
      linarith only [hh,u2,u3,tol]
    linarith
  have valid : bottom r j ≤ crest r j ∧ u*crest r j ≤ countTo a (crest r j) := ⟨(endpoints r j).1.le,ok⟩
  have hp : ∃ n : ℕ, bottom r j ≤ n ∧ u*n ≤ countTo a n := ⟨_, valid⟩
  let x := Nat.find hp
  obtain ⟨lo,lb⟩ : bottom r j ≤ x ∧ u*x ≤ countTo a x := Nat.find_spec hp
  have hi : x ≤ crest r j := Nat.find_min' hp valid
  have pos : 0 < x := by have := bottom_ge_succ r j; omega
  have xp : (0:ℝ) < x := by exact_mod_cast pos
  have tol := uC j (by omega) x lo
  have lb' : u ≤ density a x := (le_div_iff₀ xp).mpr lb
  refine ⟨x,lo,hi,?_⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lb'),sub_lt_iff_lt_add]
  unfold density
  rw [div_lt_iff₀ xp]
  by_cases h : bottom r j = x
  · have cl : 7*(countTo a (bottom r j):ℝ)-4*bottom r j =
        lossLow r+(stepLow r:ℝ)*j := by
      have b := bottom_count g j
      unfold low at b
      exact_mod_cast b
    have err := uB j (by omega) x lo
    rw [h] at cl
    have := mul_le_mul_of_nonneg_right hl xp.le
    linarith [mul_pos he xp]
  have prev : ¬(bottom r j ≤ x-1 ∧ u*((x-1:ℕ):ℝ) ≤ countTo a (x-1)) :=
    Nat.find_min hp (show x-1 < x by omega)
  have pr : (countTo a (x-1):ℝ) < u*((x-1:ℕ):ℝ) := lt_of_not_ge (fun h' => prev ⟨by omega,h'⟩)
  rw [Nat.cast_sub pos,Nat.cast_one] at pr
  have step : (countTo a x:ℝ) ≤ countTo a (x-1)+1 := by
    have hh := count_step g (x-1)
    rw [Nat.sub_add_cancel pos] at hh
    exact_mod_cast hh
  linarith [Nat.cast_nonneg (α:=ℝ) j]

/-- Exact set of subsequential limits of the counting ratios. -/
theorem density_interval (g : Greedy (rule (coef r)) a) (u : ℝ) :
    MapClusterPt u atTop (density a) ↔ u ∈ Set.Icc ((4:ℝ)/7) (upper r) := by
  constructor
  · intro hu
    constructor
    · by_contra! h
      have hh := hu.frequently (gt_mem_nhds h)
      obtain ⟨x,hx,lo,_⟩ := (hh.and_eventually (eventual_band g)).exists
      exact not_lt_of_ge lo hx
    · by_contra! h
      have hh := hu.frequently (lt_mem_nhds h)
      obtain ⟨x,hx,_,hi⟩ := (hh.and_eventually (eventual_band g)).exists
      exact not_lt_of_ge hi hx
  · rintro ⟨hl,hu⟩
    apply mapClusterPt_iff_frequently.mpr
    intro S hs
    obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (stage_crossing g hl hu he)
    apply frequently_atTop.mpr
    intro k
    obtain ⟨x,hx,_,inside⟩ := hJ (J+k) (by omega)
    have := bottom_ge_succ r (J+k)
    exact ⟨x,by omega,ball (Metric.mem_ball.mpr inside)⟩

theorem density_subsequence (g : Greedy (rule (coef r)) a) {u : ℝ} (lo : 4/7 ≤ u) (hi : u ≤ upper r) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (density a ∘ f) atTop (nhds u) :=
  ((density_interval g u).mpr ⟨lo,hi⟩).tendsto_subseq

theorem no_density (g : Greedy (rule (coef r)) a) :
    ¬ ∃ u, Tendsto (density a) atTop (nhds u) := by
  rintro ⟨u,hu⟩
  obtain ⟨i,si,lo⟩ := density_subsequence g (u:=4/7) le_rfl (apart r).le
  obtain ⟨k,sk,hi⟩ := density_subsequence g (u:=upper r) (apart r).le le_rfl
  have l := tendsto_nhds_unique lo (hu.comp si.tendsto_atTop)
  have h := tendsto_nhds_unique hi (hu.comp sk.tendsto_atTop)
  exact (apart r).ne (l.trans h.symm)

theorem concrete {a : ℕ → ℤ} (g : Greedy (rule 134442) a) (u : ℝ) :
    MapClusterPt u atTop (density a) ↔ u ∈ Set.Icc ((4:ℝ)/7) (89628/134443) := by
  have eq : upper 0=89628/134443 := by norm_num [upper,numer,denom,factor]
  rw [← eq]
  exact density_interval (r:=0) g u

end SignedGreedy.Quint
