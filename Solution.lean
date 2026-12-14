module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic

@[expose] public section

open Filter Topology Finset

namespace A363170

/-- The positive powerful integers, including 1. -/
def Powerful (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p

private theorem factorization_square_cube (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (a ^ 2 * b ^ 3).factorization p = 2 * a.factorization p + 3 * b.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.factorization_pow, Nat.factorization_pow]
  simp

theorem powerful_square_cube (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Powerful (a ^ 2 * b ^ 3) := by
  refine ⟨by positivity, ?_⟩
  intro p hp
  have hn : (a ^ 2 * b ^ 3).factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  rw [factorization_square_cube a b ha hb] at hn ⊢
  omega

private theorem prod_pos_of_le_factorization {n : ℕ} {f : ℕ →₀ ℕ}
    (hf : f ≤ n.factorization) : 0 < f.prod (· ^ ·) := by
  unfold Finsupp.prod
  refine Finset.prod_pos ?_
  intro p hp
  have hp' : p ∈ n.primeFactors :=
    Nat.support_factorization n ▸ Finsupp.support_mono hf hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp').pos _

theorem exists_square_cube {n : ℕ} (hn : Powerful n) :
    ∃ a b : ℕ, 0 < a ∧ Squarefree b ∧ n = a ^ 2 * b ^ 3 := by
  let af := n.factorization.mapRange (fun e => e / 2 - e % 2) (by rfl)
  let bf := n.factorization.mapRange (fun e => e % 2) (by rfl)
  have haf (p : ℕ) : af p = n.factorization p / 2 - n.factorization p % 2 := rfl
  have hbf (p : ℕ) : bf p = n.factorization p % 2 := rfl
  have hale : af ≤ n.factorization := by
    intro p
    rw [haf]
    omega
  have hble : bf ≤ n.factorization := by
    intro p
    rw [hbf]
    omega
  let a := af.prod (· ^ ·)
  let b := bf.prod (· ^ ·)
  have ha : 0 < a := prod_pos_of_le_factorization hale
  have hb : 0 < b := prod_pos_of_le_factorization hble
  have hafac : a.factorization = af := Nat.factorization_prod_pow_eq_self_of_le_factorization hale
  have hbfac : b.factorization = bf := Nat.factorization_prod_pow_eq_self_of_le_factorization hble
  refine ⟨a, b, ha, Nat.squarefree_of_factorization_le_one hb.ne' ?_, ?_⟩
  · intro p
    rw [hbfac, hbf]
    omega
  · refine Nat.eq_of_factorization_eq hn.1.ne' (by positivity) ?_
    intro p
    rw [factorization_square_cube a b ha hb, hafac, hbfac, haf, hbf]
    have hlarge : n.factorization p = 0 ∨ 2 ≤ n.factorization p := by
      by_cases hz : n.factorization p = 0
      · exact Or.inl hz
      · exact Or.inr (hn.2 p (by simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using hz))
    omega

theorem square_cube_unique {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hb : Squarefree b) (hd : Squarefree d) (h : a ^ 2 * b ^ 3 = c ^ 2 * d ^ 3) :
    a = c ∧ b = d := by
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hfac (p : ℕ) :
      2 * a.factorization p + 3 * b.factorization p =
        2 * c.factorization p + 3 * d.factorization p := by
    rw [← factorization_square_cube _ _ ha hbpos, ← factorization_square_cube _ _ hc hdpos, h]
  have hbf (p : ℕ) : b.factorization p = d.factorization p := by
    have hb' := hb.natFactorization_le_one p
    have hd' := hd.natFactorization_le_one p
    have he := hfac p
    omega
  refine ⟨Nat.eq_of_factorization_eq ha.ne' hc.ne' ?_, Nat.eq_of_factorization_eq hb.ne_zero hd.ne_zero hbf⟩
  intro p
  have he := hfac p
  rw [hbf p] at he
  omega


/-- The number of powerful integers through a given cutoff, with 1 included. -/
noncomputable def powerfulCount (X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 X).filter Powerful).card

theorem powerfulCount_eq_sum (X : ℕ) :
    powerfulCount X =
      ∑ b ∈ (Finset.Icc 1 X).filter Squarefree, Nat.sqrt (X / b ^ 3) := by
  classical
  let bases := (Finset.Icc 1 X).filter Squarefree
  let grid := bases.sigma (fun b => Finset.Icc 1 (Nat.sqrt (X / b ^ 3)))
  let value (x : Σ _ : ℕ, ℕ) := x.2 ^ 2 * x.1 ^ 3
  have hmem (x : Σ _ : ℕ, ℕ) :
      x ∈ grid ↔ 0 < x.2 ∧ Squarefree x.1 ∧ value x ≤ X := by
    dsimp [grid, bases, value]
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.one_le_iff_ne_zero]
    constructor
    · rintro ⟨⟨⟨hb, -⟩, hsq⟩, ha, hbound⟩
      have hbpos : 0 < x.1 ^ 3 := pow_pos (Nat.pos_of_ne_zero hb) _
      exact ⟨Nat.pos_of_ne_zero ha, hsq,
        (Nat.le_div_iff_mul_le hbpos).mp (Nat.le_sqrt'.mp hbound)⟩
    · rintro ⟨ha, hsq, hbound⟩
      have hb := Nat.pos_of_ne_zero hsq.ne_zero
      have hble : x.1 ≤ X :=
        (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
          ((Nat.le_mul_of_pos_left _ (pow_pos ha 2)).trans hbound)
      exact ⟨⟨⟨hsq.ne_zero, hble⟩, hsq⟩, ha.ne',
        Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (pow_pos hb 3)).mpr hbound)⟩
  have himage : grid.image value = (Finset.Icc 1 X).filter Powerful := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (hmem x).mp hx with ⟨ha, hsq, hbound⟩
      have hs := powerful_square_cube x.2 x.1 ha (Nat.pos_of_ne_zero hsq.ne_zero)
      exact ⟨⟨hs.1, hbound⟩, hs⟩
    · rintro ⟨⟨-, hbound⟩, hn⟩
      rcases exists_square_cube hn with ⟨a, b, ha, hsq, rfl⟩
      exact ⟨⟨b, a⟩, (hmem ⟨b, a⟩).mpr ⟨ha, hsq, hbound⟩, rfl⟩
  have hinj : Set.InjOn value (↑grid : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy hxy
    rcases x with ⟨b, a⟩
    rcases y with ⟨d, c⟩
    obtain ⟨ha, hb, -⟩ := (hmem ⟨b, a⟩).mp hx
    obtain ⟨hc, hd, -⟩ := (hmem ⟨d, c⟩).mp hy
    obtain ⟨rfl, rfl⟩ := square_cube_unique ha hc hb hd hxy
    rfl
  unfold powerfulCount
  rw [← himage, Finset.card_image_of_injOn hinj]
  simp [grid, bases, Finset.card_sigma]

noncomputable def baseWeight (b : ℕ) : ℝ :=
  if Squarefree b then 1 / Real.sqrt ((b : ℝ) ^ 3) else 0

noncomputable def countTerm (X b : ℕ) : ℝ :=
  if Squarefree b then (Nat.sqrt (X / b ^ 3) : ℝ) / Real.sqrt (X : ℝ) else 0

private theorem sqrt_cube (b : ℕ) :
    Real.sqrt ((b : ℝ) ^ 3) = (b : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  rw [show (3 / 2 : ℝ) = (3 : ℕ) * (1 / 2 : ℝ) by norm_num,
    Real.rpow_natCast_mul (by positivity)]

theorem baseWeight_summable : Summable baseWeight := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).of_nonneg_of_le
    (fun b => by unfold baseWeight; split <;> positivity) ?_
  intro b
  unfold baseWeight
  rw [sqrt_cube]
  split
  · exact le_rfl
  · positivity

private theorem sqrt_div_bounds (X d : ℕ) (hd : 0 < d) :
    (Nat.sqrt (X / d) : ℝ) ≤ Real.sqrt ((X : ℝ) / d) ∧
      Real.sqrt ((X : ℝ) / d) < (Nat.sqrt (X / d) : ℝ) + 1 := by
  have h₁ : (Nat.sqrt (X / d)) ^ 2 * d ≤ X :=
    (Nat.le_div_iff_mul_le hd).mp (Nat.sqrt_le' _)
  have h₂ : X < (Nat.sqrt (X / d) + 1) ^ 2 * d := by
    by_contra! hx
    have hh := (Nat.le_div_iff_mul_le hd).mpr hx
    exact (Nat.not_succ_le_self _) (Nat.le_sqrt'.mpr hh)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h₁' : (Nat.sqrt (X / d) : ℝ) ^ 2 ≤ (X : ℝ) / d :=
    (le_div_iff₀ hd').mpr (by exact_mod_cast h₁)
  have h₂' : (X : ℝ) / d < ((Nat.sqrt (X / d) : ℝ) + 1) ^ 2 :=
    (div_lt_iff₀ hd').mpr (by exact_mod_cast h₂)
  have hl := Real.sqrt_le_sqrt h₁'
  have hu := (Real.sqrt_lt_sqrt_iff (by positivity : 0 ≤ (X : ℝ) / d)).mpr h₂'
  rw [Real.sqrt_sq (by positivity)] at hl
  rw [Real.sqrt_sq (by positivity)] at hu
  exact ⟨hl, hu⟩

theorem countTerm_bounds (X b : ℕ) (hX : 0 < X) :
    baseWeight b - (Real.sqrt (X : ℝ))⁻¹ ≤ countTerm X b ∧
      countTerm X b ≤ baseWeight b := by
  by_cases hb : Squarefree b
  · simp only [baseWeight, countTerm, if_pos hb]
    have hbpos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
    have hS : 0 < Real.sqrt (X : ℝ) := by positivity
    obtain ⟨hl, hu⟩ := sqrt_div_bounds X (b ^ 3) (pow_pos hbpos 3)
    rw [Nat.cast_pow, Real.sqrt_div (by positivity : 0 ≤ (X : ℝ))] at hl hu
    refine ⟨?_, ?_⟩
    · apply (le_div_iff₀ hS).mpr
      rw [sub_mul, inv_mul_cancel₀ hS.ne', div_mul_eq_mul_div, one_mul]
      linarith
    · apply (div_le_iff₀ hS).mpr
      rwa [div_mul_eq_mul_div, one_mul]
  · simp only [countTerm, baseWeight, if_neg hb, zero_sub, neg_nonpos]
    exact ⟨by positivity, le_rfl⟩

theorem countTerm_tendsto (b : ℕ) :
    Tendsto (fun X : ℕ => countTerm X b) atTop (𝓝 (baseWeight b)) := by
  have hs : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun X : ℕ => baseWeight b - (Real.sqrt (X : ℝ))⁻¹)
    ?_ tendsto_const_nhds ?_ ?_
  · simpa only [sub_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := baseWeight b)).sub hi
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    exact (countTerm_bounds X b hX).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    exact (countTerm_bounds X b hX).2

private theorem countTerm_eq_zero_of_lt (X b : ℕ) (hb : X < b) : countTerm X b = 0 := by
  unfold countTerm
  split
  · have hpow := hb.trans_le (Nat.le_self_pow (by decide : 3 ≠ 0) b)
    rw [Nat.div_eq_of_lt hpow]
    norm_num
  · rfl

theorem powerfulCount_tendsto :
    Tendsto (fun X : ℕ => (powerfulCount X : ℝ) / Real.sqrt (X : ℝ))
      atTop (𝓝 (∑' b, baseWeight b)) := by
  classical
  have hbound : ∀ᶠ X : ℕ in atTop, ∀ b, ‖countTerm X b‖ ≤ baseWeight b := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX b
    rw [Real.norm_of_nonneg (by unfold countTerm; split <;> positivity)]
    exact (countTerm_bounds X b hX).2
  have ht := tendsto_tsum_of_dominated_convergence baseWeight_summable countTerm_tendsto hbound
  have heq (X : ℕ) :
      (∑' b, countTerm X b) = (powerfulCount X : ℝ) / Real.sqrt (X : ℝ) := by
    rw [tsum_eq_sum (s := (Finset.Icc 1 X).filter Squarefree)]
    · rw [powerfulCount_eq_sum, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      simp [countTerm, (Finset.mem_filter.mp hb).2, div_eq_mul_inv]
    · intro b hb
      by_cases hs : Squarefree b
      · have hbpos : 1 ≤ b := Nat.pos_of_ne_zero hs.ne_zero
        exact countTerm_eq_zero_of_lt X b (by simpa [Finset.mem_filter, Finset.mem_Icc, hbpos, hs] using hb)
      · simp [countTerm, hs]
  simpa only [heq] using ht


theorem one_le_baseWeight_tsum : 1 ≤ ∑' b, baseWeight b := by
  have h := baseWeight_summable.le_tsum (i := 1) (fun b _ => by
    unfold baseWeight
    split <;> positivity)
  simpa [baseWeight] using h

/-- The limiting probability of a particular squarefree cubic factor. -/
theorem squarefree_factor_tendsto (b : ℕ) :
    Tendsto (fun X : ℕ =>
      (if Squarefree b then (Nat.sqrt (X / b ^ 3) : ℝ) else 0) / (powerfulCount X : ℝ))
      atTop (𝓝 (baseWeight b / (∑' c, baseWeight c))) := by
  have hpositive : 0 < ∑' c, baseWeight c := lt_of_lt_of_le zero_lt_one one_le_baseWeight_tsum
  refine ((countTerm_tendsto b).div powerfulCount_tendsto hpositive.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hs : Real.sqrt (X : ℝ) ≠ 0 := by positivity
  simp only [countTerm]
  split <;> simp [div_div_div_cancel_right₀, hs]

/-- A window thinner than a single added weight can contain at most one subset on any chain. -/
theorem weighted_subset_window_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (width lower : ℝ)
    (hwidth : 0 ≤ width) (hw : ∀ i, width ≤ w i) :
    ((Finset.univ.powerset).filter
      (fun s : Finset ι => lower ≤ ∑ i ∈ s, w i ∧ (∑ i ∈ s, w i) < lower + width)).card ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  let family := (Finset.univ.powerset).filter
    (fun s : Finset ι => lower ≤ ∑ i ∈ s, w i ∧ (∑ i ∈ s, w i) < lower + width)
  change family.card ≤ _
  apply IsAntichain.sperner
  intro s hs t ht hne hst
  have hs' := (Finset.mem_filter.mp (show s ∈ family from hs)).2.1
  have ht' := (Finset.mem_filter.mp (show t ∈ family from ht)).2.2
  have hstrict : s ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨hst, hne⟩
  obtain ⟨i, hit, his⟩ := Finset.exists_of_ssubset hstrict
  have hle : insert i s ⊆ t := Finset.insert_subset_iff.mpr ⟨hit, hst⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hle
    (fun j _ _ => hwidth.trans (hw j))
  rw [Finset.sum_insert his] at hsum
  exact (not_lt_of_ge ((add_le_add (hw i) hs').trans hsum)) (by simpa [add_comm] using ht')

end A363170
