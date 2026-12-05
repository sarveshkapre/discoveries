import PrincipalFinite

/-! The principal-extension entropy formula follows by dividing the finite
bounds by word length and sending the repetition count to infinity. -/
namespace CsirmazAudit
open Real Filter Topology

noncomputable def binCount (rate : ℝ) (denom blocks : ℕ) : ℕ :=
  ⌈exp (rate * ((blocks : ℝ) * denom))⌉₊

theorem binCount_pos (rate : ℝ) (denom blocks : ℕ) : 0 < binCount rate denom blocks :=
  Nat.ceil_pos.mpr (exp_pos _)

noncomputable instance binsNeZero (rate : ℝ) (denom blocks : ℕ) :
    NeZero (binCount rate denom blocks) := ⟨(binCount_pos _ _ _).ne'⟩

theorem binCount_log_rate (rate : ℝ) (denom : ℕ) (hd : 0 < denom) (hr : 0 ≤ rate) :
    Tendsto (fun k : ℕ ↦ log (binCount rate denom k) / ((k : ℝ) * denom)) atTop (𝓝 rate) := by
  have growing : Tendsto (fun k : ℕ ↦ (k : ℝ) * denom) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hd)
  have vanished : Tendsto (fun k : ℕ ↦ log 2 / ((k : ℝ) * denom)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop growing
  have up := (tendsto_const_nhds (x := rate)).add vanished
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hp : (0 : ℝ) < (k : ℝ) * denom := mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hd)
    apply (le_div_iff₀ hp).mpr
    rw [← log_exp (rate * ((k : ℝ) * denom))]
    exact log_le_log (exp_pos _) (Nat.le_ceil _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hp : (0 : ℝ) < (k : ℝ) * denom := mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hd)
    have big : 1 ≤ exp (rate * ((k : ℝ) * denom)) := Real.one_le_exp (mul_nonneg hr hp.le)
    have ceil : (binCount rate denom k : ℝ) ≤ 2 * exp (rate * ((k : ℝ) * denom)) := by
      unfold binCount
      linarith [Nat.ceil_lt_add_one (exp_pos (rate * ((k : ℝ) * denom))).le]
    have upper := log_le_log (Nat.cast_pos.mpr (binCount_pos rate denom k)) ceil
    rw [Real.log_mul (by norm_num) (exp_ne_zero _), log_exp] at upper
    exact (div_le_iff₀ hp).mpr (by rw [add_mul, div_mul_cancel₀ _ hp.ne']; linarith)

theorem principal_typeclass_limit
    {A B Q : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype Q] [Nonempty Q]
    {V : Q → Type} [∀ q, Fintype (V q)] [∀ q, DecidableEq (V q)]
    {denom : ℕ} (word : Fin denom → A) (hd : 0 < denom)
    (coord : A → B) (view : (q : Q) → A → V q) (rate : ℝ) (hr : 0 ≤ rate)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let seed := repeatedWord word n
      letI : Nonempty (TypeClass seed) := ⟨⟨seed, Equiv.refl _, rfl⟩⟩
      ∃ hash : TypeClass (coord ∘ seed) → ZMod (binCount rate denom n),
        ∀ q,
          |entropy (margin (fun x : TypeClass seed ↦
            (TypeClass.project seed (view q) x, hash (TypeClass.project seed coord x)))
              (uniformLaw (TypeClass seed)).prob) / ((n : ℝ) * denom) -
            min (empiricalEntropy ((fun a ↦ (view q a, coord a)) ∘ word))
              (empiricalEntropy (view q ∘ word) + rate)| < ε := by
  classical
  let length (n : ℕ) : ℝ := (n : ℝ) * denom
  let joint (q : Q) (a : A) := (view q a, coord a)
  let mid (q : Q) (n : ℕ) : ℝ :=
    min (log (Fintype.card (TypeClass (repeatedWord (joint q ∘ word) n))) / length n)
      (log (Fintype.card (TypeClass (repeatedWord (view q ∘ word) n))) / length n +
        log (binCount rate denom n) / length n)
  let target (q : Q) : ℝ :=
    min (empiricalEntropy (joint q ∘ word)) (empiricalEntropy (view q ∘ word) + rate)
  have squeeze (q : Q) : Tendsto (mid q) atTop (𝓝 (target q)) :=
    (repeated_typeclass_rate (joint q ∘ word)).min
      ((repeated_typeclass_rate (view q ∘ word)).add (binCount_log_rate rate denom hd hr))
  have near : ∀ᶠ n : ℕ in atTop, ∀ q, |mid q n - target q| < ε / 2 := by
    rw [eventually_all]
    intro q
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (squeeze q) (ε / 2) (half_pos hε)
  have growing : Tendsto length atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hd)
  have vanishes : Tendsto (fun n ↦ log (2 * Fintype.card Q) / length n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop growing
  have small := (tendsto_order.1 vanishes).2 (ε / 2) (half_pos hε)
  filter_upwards [near, small, eventually_gt_atTop (0 : ℕ)] with n close loss hn
  let seed := repeatedWord word n
  have hp : 0 < length n := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
  obtain ⟨hash, band⟩ := hash_entropy_band (G := ZMod (binCount rate denom n)) seed coord view
  refine ⟨hash, fun q ↦ ?_⟩
  have h := band q
  dsimp only at h
  rw [ZMod.card] at h
  have standard (u v : ℝ) : min u v / length n = min (u / length n) (v / length n) :=
    Monotone.map_min (fun _ _ hab ↦ div_le_div_of_nonneg_right hab hp.le)
  have up := div_le_div_of_nonneg_right h.2 hp.le
  have lo := div_le_div_of_nonneg_right h.1 hp.le
  rw [standard, add_div] at up
  rw [sub_div, standard, add_div] at lo
  have closeQ := abs_lt.mp (close q)
  apply abs_lt.mpr
  constructor
  · exact (show -ε < mid q n - log (2 * Fintype.card Q) / length n - target q by
      linarith [closeQ.1, loss]).trans_le (sub_le_sub_right lo _)
  · exact (sub_le_sub_right up _).trans_lt (closeQ.2.trans (half_lt_self hε))

#print axioms binCount_log_rate
#print axioms principal_typeclass_limit
end CsirmazAudit
